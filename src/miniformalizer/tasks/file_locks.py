from __future__ import annotations

import asyncio
import json
import os
import threading
from abc import ABC, abstractmethod
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Optional

STATE_DIRNAME = ".miniformalizer"
WORKER_POOL_STATE_DIRNAME = "worker-pool-state"
LOCK_FILENAME = "file_locks.json"

def _utc_now() -> datetime:
    return datetime.now(timezone.utc).replace(microsecond=0)

def _resolve_path(path: str) -> str:
    raw = (path or "").strip()
    if not raw:
        return ""
    candidate = Path(raw).expanduser()
    if not candidate.is_absolute():
        candidate = (Path.cwd() / candidate).resolve()
    else:
        candidate = candidate.resolve()
    return str(candidate)

def _cleanup_expired_entries(locks: dict[str, Any]) -> dict[str, Any]:
    now = _utc_now()
    cleaned: dict[str, Any] = {}
    for file_path, entry in locks.items():
        if not isinstance(entry, dict):
            continue
        pid = entry.get("pid")
        if isinstance(pid, int) and not _pid_alive(pid):
            continue
        expires_at = str(entry.get("expires_at", "") or "").strip()
        if expires_at:
            try:
                expiry = datetime.fromisoformat(expires_at)
            except ValueError:
                expiry = now
            if expiry <= now:
                continue
        cleaned[str(file_path)] = entry
    return cleaned

def _pid_alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
        return True
    except (ProcessLookupError, PermissionError):
        return False

def _project_lock_root(start: Optional[Path] = None) -> Path:
    base = (start or Path.cwd()).resolve()
    for candidate in (base, *base.parents):
        if (candidate / STATE_DIRNAME / "project.yaml").is_file():
            return candidate / STATE_DIRNAME / WORKER_POOL_STATE_DIRNAME
    return base / STATE_DIRNAME / WORKER_POOL_STATE_DIRNAME

def _lock_file_path(start: Optional[Path] = None) -> Path:
    return _project_lock_root(start) / LOCK_FILENAME

def _read_payload(lock_file: Path) -> dict[str, Any]:
    if not lock_file.is_file():
        return {"version": 1, "locks": {}}
    try:
        payload = json.loads(lock_file.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {"version": 1, "locks": {}}
    if not isinstance(payload, dict):
        return {"version": 1, "locks": {}}
    if not isinstance(payload.get("locks"), dict):
        payload["locks"] = {}
    payload.setdefault("version", 1)
    return payload

def _write_payload(lock_file: Path, payload: dict[str, Any]) -> None:
    lock_file.parent.mkdir(parents=True, exist_ok=True)
    tmp = lock_file.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(payload, indent=2, sort_keys=True), encoding="utf-8")
    tmp.replace(lock_file)

class BaseLock(ABC):
    @abstractmethod
    def acquire(
        self,
        path: str,
        *,
        owner_id: str,
        purpose: str = "",
        ttl_seconds: int = 1800,
        force: bool = False,
    ) -> dict[str, Any]: ...

    @abstractmethod
    def release(self, path: str, *, owner_id: str, force: bool = False) -> dict[str, Any]: ...

    @abstractmethod
    def release_all(self, *, owner_id: str) -> dict[str, Any]: ...

    @abstractmethod
    def list_locks(self) -> list[dict[str, Any]]: ...

    @abstractmethod
    def describe(self, path: str) -> dict[str, Any]: ...

class AsyncBaseLock(ABC):
    @abstractmethod
    async def acquire(
        self,
        path: str,
        *,
        owner_id: str,
        purpose: str = "",
        ttl_seconds: int = 1800,
        force: bool = False,
    ) -> dict[str, Any]: ...

    @abstractmethod
    async def release(self, path: str, *, owner_id: str, force: bool = False) -> dict[str, Any]: ...

    @abstractmethod
    async def release_all(self, *, owner_id: str) -> dict[str, Any]: ...

    @abstractmethod
    async def list_locks(self) -> list[dict[str, Any]]: ...

    @abstractmethod
    async def describe(self, path: str) -> dict[str, Any]: ...

class FileLock(BaseLock):


    def __init__(self, project_root: Optional[Path] = None) -> None:
        self._project_root = project_root
        self._mutex = threading.Lock()

    @property
    def _lock_file(self) -> Path:
        return _lock_file_path(self._project_root)

    def _read_clean_write(self) -> dict[str, Any]:
        payload = _read_payload(self._lock_file)
        payload["locks"] = _cleanup_expired_entries(payload.get("locks") or {})
        _write_payload(self._lock_file, payload)
        return payload

    def acquire(
        self,
        path: str,
        *,
        owner_id: str,
        purpose: str = "",
        ttl_seconds: int = 1800,
        force: bool = False,
    ) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {"success": False, "error": "path required"}
        owner = (owner_id or "").strip()
        if not owner:
            return {"success": False, "error": "owner_id required"}
        ttl = max(60, int(ttl_seconds or 1800))
        now = _utc_now()
        expires_at = (now + timedelta(seconds=ttl)).isoformat()

        with self._mutex:
            payload = self._read_clean_write()
            locks = payload.setdefault("locks", {})
            current = locks.get(normalized)
            if isinstance(current, dict):
                current_owner = str(current.get("owner_id", "") or "")
                if current_owner and current_owner != owner and not force:
                    return {
                        "success": False,
                        "error": f"File is locked by {current_owner}",
                        "lock": {"path": normalized, **current},
                    }
            locks[normalized] = {
                "owner_id": owner,
                "pid": os.getpid(),
                "purpose": purpose.strip(),
                "created_at": str((current or {}).get("created_at", "") or now.isoformat()),
                "updated_at": now.isoformat(),
                "expires_at": expires_at,
            }
            _write_payload(self._lock_file, payload)
        return {
            "success": True,
            "path": normalized,
            "owner_id": owner,
            "purpose": purpose.strip(),
            "expires_at": expires_at,
        }

    def release(self, path: str, *, owner_id: str, force: bool = False) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {"success": False, "error": "path required"}
        owner = (owner_id or "").strip()
        if not owner and not force:
            return {"success": False, "error": "owner_id required"}

        with self._mutex:
            payload = self._read_clean_write()
            locks = payload.setdefault("locks", {})
            current = locks.get(normalized)
            if not isinstance(current, dict):
                return {"success": True, "released": False, "path": normalized}
            current_owner = str(current.get("owner_id", "") or "")
            if current_owner and current_owner != owner and not force:
                return {
                    "success": False,
                    "error": f"File is locked by {current_owner}",
                    "path": normalized,
                }
            locks.pop(normalized, None)
            _write_payload(self._lock_file, payload)
        return {"success": True, "released": True, "path": normalized}

    def release_all(self, *, owner_id: str) -> dict[str, Any]:
        owner = (owner_id or "").strip()
        if not owner:
            return {"success": False, "error": "owner_id required"}
        released: list[str] = []
        with self._mutex:
            payload = self._read_clean_write()
            locks = payload.setdefault("locks", {})
            for file_path, entry in list(locks.items()):
                if isinstance(entry, dict) and str(entry.get("owner_id", "") or "") == owner:
                    locks.pop(file_path, None)
                    released.append(file_path)
            _write_payload(self._lock_file, payload)
        return {"success": True, "released": released, "count": len(released)}

    def list_locks(self) -> list[dict[str, Any]]:
        with self._mutex:
            payload = self._read_clean_write()
        result = []
        for file_path, entry in sorted(payload["locks"].items()):
            item = dict(entry)
            item["path"] = file_path
            result.append(item)
        return result

    def describe(self, path: str) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {}
        with self._mutex:
            payload = self._read_clean_write()
        entry = payload["locks"].get(normalized)
        if not isinstance(entry, dict):
            return {}
        out = dict(entry)
        out["path"] = normalized
        return out

class InMemoryLock(BaseLock):


    def __init__(self) -> None:
        self._locks: dict[str, dict[str, Any]] = {}
        self._mutex = threading.Lock()

    def _cleanup(self) -> None:
        self._locks = _cleanup_expired_entries(self._locks)

    def acquire(
        self,
        path: str,
        *,
        owner_id: str,
        purpose: str = "",
        ttl_seconds: int = 1800,
        force: bool = False,
    ) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {"success": False, "error": "path required"}
        owner = (owner_id or "").strip()
        if not owner:
            return {"success": False, "error": "owner_id required"}
        ttl = max(60, int(ttl_seconds or 1800))
        now = _utc_now()
        expires_at = (now + timedelta(seconds=ttl)).isoformat()

        with self._mutex:
            self._cleanup()
            current = self._locks.get(normalized)
            if isinstance(current, dict):
                current_owner = str(current.get("owner_id", "") or "")
                if current_owner and current_owner != owner and not force:
                    return {
                        "success": False,
                        "error": f"File is locked by {current_owner}",
                        "lock": {"path": normalized, **current},
                    }
            self._locks[normalized] = {
                "owner_id": owner,
                "pid": os.getpid(),
                "purpose": purpose.strip(),
                "created_at": str((current or {}).get("created_at", "") or now.isoformat()),
                "updated_at": now.isoformat(),
                "expires_at": expires_at,
            }
        return {
            "success": True,
            "path": normalized,
            "owner_id": owner,
            "purpose": purpose.strip(),
            "expires_at": expires_at,
        }

    def release(self, path: str, *, owner_id: str, force: bool = False) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {"success": False, "error": "path required"}
        owner = (owner_id or "").strip()
        if not owner and not force:
            return {"success": False, "error": "owner_id required"}

        with self._mutex:
            self._cleanup()
            current = self._locks.get(normalized)
            if not isinstance(current, dict):
                return {"success": True, "released": False, "path": normalized}
            current_owner = str(current.get("owner_id", "") or "")
            if current_owner and current_owner != owner and not force:
                return {
                    "success": False,
                    "error": f"File is locked by {current_owner}",
                    "path": normalized,
                }
            self._locks.pop(normalized, None)
        return {"success": True, "released": True, "path": normalized}

    def release_all(self, *, owner_id: str) -> dict[str, Any]:
        owner = (owner_id or "").strip()
        if not owner:
            return {"success": False, "error": "owner_id required"}
        released: list[str] = []
        with self._mutex:
            self._cleanup()
            for file_path, entry in list(self._locks.items()):
                if isinstance(entry, dict) and str(entry.get("owner_id", "") or "") == owner:
                    self._locks.pop(file_path, None)
                    released.append(file_path)
        return {"success": True, "released": released, "count": len(released)}

    def list_locks(self) -> list[dict[str, Any]]:
        with self._mutex:
            self._cleanup()
            result = []
            for file_path, entry in sorted(self._locks.items()):
                item = dict(entry)
                item["path"] = file_path
                result.append(item)
        return result

    def describe(self, path: str) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {}
        with self._mutex:
            self._cleanup()
            entry = self._locks.get(normalized)
        if not isinstance(entry, dict):
            return {}
        out = dict(entry)
        out["path"] = normalized
        return out

class AsyncInMemoryLock(AsyncBaseLock):


    def __init__(self) -> None:
        self._locks: dict[str, dict[str, Any]] = {}
        self._mutex = asyncio.Lock()

    def _cleanup(self) -> None:
        self._locks = _cleanup_expired_entries(self._locks)

    async def acquire(
        self,
        path: str,
        *,
        owner_id: str,
        purpose: str = "",
        ttl_seconds: int = 1800,
        force: bool = False,
    ) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {"success": False, "error": "path required"}
        owner = (owner_id or "").strip()
        if not owner:
            return {"success": False, "error": "owner_id required"}
        ttl = max(60, int(ttl_seconds or 1800))
        now = _utc_now()
        expires_at = (now + timedelta(seconds=ttl)).isoformat()

        async with self._mutex:
            self._cleanup()
            current = self._locks.get(normalized)
            if isinstance(current, dict):
                current_owner = str(current.get("owner_id", "") or "")
                if current_owner and current_owner != owner and not force:
                    return {
                        "success": False,
                        "error": f"File is locked by {current_owner}",
                        "lock": {"path": normalized, **current},
                    }
            self._locks[normalized] = {
                "owner_id": owner,
                "pid": os.getpid(),
                "purpose": purpose.strip(),
                "created_at": str((current or {}).get("created_at", "") or now.isoformat()),
                "updated_at": now.isoformat(),
                "expires_at": expires_at,
            }
        return {
            "success": True,
            "path": normalized,
            "owner_id": owner,
            "purpose": purpose.strip(),
            "expires_at": expires_at,
        }

    async def release(self, path: str, *, owner_id: str, force: bool = False) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {"success": False, "error": "path required"}
        owner = (owner_id or "").strip()
        if not owner and not force:
            return {"success": False, "error": "owner_id required"}

        async with self._mutex:
            self._cleanup()
            current = self._locks.get(normalized)
            if not isinstance(current, dict):
                return {"success": True, "released": False, "path": normalized}
            current_owner = str(current.get("owner_id", "") or "")
            if current_owner and current_owner != owner and not force:
                return {
                    "success": False,
                    "error": f"File is locked by {current_owner}",
                    "path": normalized,
                }
            self._locks.pop(normalized, None)
        return {"success": True, "released": True, "path": normalized}

    async def release_all(self, *, owner_id: str) -> dict[str, Any]:
        owner = (owner_id or "").strip()
        if not owner:
            return {"success": False, "error": "owner_id required"}
        released: list[str] = []
        async with self._mutex:
            self._cleanup()
            for file_path, entry in list(self._locks.items()):
                if isinstance(entry, dict) and str(entry.get("owner_id", "") or "") == owner:
                    self._locks.pop(file_path, None)
                    released.append(file_path)
        return {"success": True, "released": released, "count": len(released)}

    async def list_locks(self) -> list[dict[str, Any]]:
        async with self._mutex:
            self._cleanup()
            result = []
            for file_path, entry in sorted(self._locks.items()):
                item = dict(entry)
                item["path"] = file_path
                result.append(item)
        return result

    async def describe(self, path: str) -> dict[str, Any]:
        normalized = _resolve_path(path)
        if not normalized:
            return {}
        async with self._mutex:
            self._cleanup()
            entry = self._locks.get(normalized)
        if not isinstance(entry, dict):
            return {}
        out = dict(entry)
        out["path"] = normalized
        return out

_conv_mutex = threading.Lock()

def acquire_file_lock(
    path: str,
    *,
    owner_id: str,
    purpose: str = "",
    ttl_seconds: int = 1800,
    force: bool = False,
    project_root: Optional[Path] = None,
) -> dict[str, Any]:

    with _conv_mutex:
        return FileLock(project_root).acquire(
            path,
            owner_id=owner_id,
            purpose=purpose,
            ttl_seconds=ttl_seconds,
            force=force,
        )

def release_file_lock(
    path: str,
    *,
    owner_id: str,
    force: bool = False,
    project_root: Optional[Path] = None,
) -> dict[str, Any]:

    with _conv_mutex:
        return FileLock(project_root).release(
            path, owner_id=owner_id, force=force
        )

def release_all_file_locks(
    *,
    owner_id: str,
    project_root: Optional[Path] = None,
) -> dict[str, Any]:

    with _conv_mutex:
        return FileLock(project_root).release_all(owner_id=owner_id)

def list_file_locks(
    *,
    project_root: Optional[Path] = None,
) -> list[dict[str, Any]]:

    with _conv_mutex:
        return FileLock(project_root).list_locks()

def describe_lock(
    path: str,
    *,
    project_root: Optional[Path] = None,
) -> dict[str, Any]:

    with _conv_mutex:
        return FileLock(project_root).describe(path)
