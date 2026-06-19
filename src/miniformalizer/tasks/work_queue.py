from __future__ import annotations

import json
import threading
import uuid
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Optional

STATE_DIRNAME = ".miniformalizer"
WORKER_POOL_STATE_DIRNAME = "worker-pool-state"
QUEUE_FILENAME = "work_queue.json"

def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()

@dataclass
class WorkItem:
    id: str
    target: str
    payload: dict[str, Any] = field(default_factory=dict)
    status: str = "pending"
    owner_id: Optional[str] = None
    attempts: int = 0
    last_error: Optional[str] = None
    created_at: str = field(default_factory=_utc_now_iso)
    updated_at: str = field(default_factory=_utc_now_iso)

def _queue_path(project_root: Optional[Path]) -> Path:
    base = (project_root or Path.cwd()).resolve()
    for candidate in (base, *base.parents):
        if (candidate / STATE_DIRNAME / "project.yaml").is_file():
            return candidate / STATE_DIRNAME / WORKER_POOL_STATE_DIRNAME / QUEUE_FILENAME
    return base / STATE_DIRNAME / WORKER_POOL_STATE_DIRNAME / QUEUE_FILENAME

class WorkQueue:


    _MAX_ATTEMPTS = 3

    def __init__(self, project_root: Optional[Path] = None) -> None:
        self.path = _queue_path(project_root)
        self._lock = threading.Lock()
        self._items: dict[str, WorkItem] = {}
        self._order: list[str] = []
        self.load()

    def load(self) -> None:
        if not self.path.is_file():
            return
        try:
            raw = json.loads(self.path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return
        with self._lock:
            self._items = {}
            self._order = []
            for entry in raw.get("items", []):
                if not isinstance(entry, dict) or "id" not in entry:
                    continue
                item = WorkItem(**{k: entry[k] for k in entry if k in WorkItem.__dataclass_fields__})
                self._items[item.id] = item
                self._order.append(item.id)

    def _snapshot_locked(self) -> None:
        self.path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_suffix(".json.tmp")
        tmp.write_text(
            json.dumps(
                {"version": 1, "items": [asdict(self._items[i]) for i in self._order]},
                indent=2,
            ),
            encoding="utf-8",
        )
        tmp.replace(self.path)

    def enqueue(self, target: str, *, payload: Optional[dict[str, Any]] = None) -> WorkItem:
        item = WorkItem(
            id=f"wi-{uuid.uuid4().hex[:8]}",
            target=target,
            payload=dict(payload or {}),
        )
        with self._lock:
            self._items[item.id] = item
            self._order.append(item.id)
            self._snapshot_locked()
        return item

    def enqueue_many(self, targets: list[str]) -> list[WorkItem]:
        return [self.enqueue(t) for t in targets]

    def claim(self, *, owner_id: str) -> Optional[WorkItem]:

        owner = (owner_id or "").strip()
        if not owner:
            raise ValueError("owner_id required")
        with self._lock:
            for wid in self._order:
                item = self._items[wid]
                if item.status == "pending":
                    item.status = "in_progress"
                    item.owner_id = owner
                    item.attempts += 1
                    item.updated_at = _utc_now_iso()
                    self._snapshot_locked()
                    return item
        return None

    def complete(self, item_id: str, *, owner_id: str) -> bool:
        with self._lock:
            item = self._items.get(item_id)
            if item is None or item.owner_id != owner_id:
                return False
            item.status = "done"
            item.updated_at = _utc_now_iso()
            self._snapshot_locked()
            return True

    def requeue(self, item_id: str, *, owner_id: str) -> bool:

        with self._lock:
            item = self._items.get(item_id)
            if item is None or item.owner_id != owner_id:
                return False
            item.status = "pending"
            item.owner_id = None
            item.attempts = max(0, item.attempts - 1)
            item.updated_at = _utc_now_iso()
            self._snapshot_locked()
            return True

    def fail(self, item_id: str, *, owner_id: str, error: str = "") -> bool:

        with self._lock:
            item = self._items.get(item_id)
            if item is None or item.owner_id != owner_id:
                return False
            item.last_error = error[:500]
            item.updated_at = _utc_now_iso()
            if item.attempts >= self._MAX_ATTEMPTS:
                item.status = "failed"
            else:
                item.status = "pending"
                item.owner_id = None
            self._snapshot_locked()
            return True

    def list(self, *, status: Optional[str] = None) -> list[WorkItem]:
        with self._lock:
            items = [self._items[i] for i in self._order]
        if status:
            items = [i for i in items if i.status == status]
        return items

    def counts(self) -> dict[str, int]:
        out = {"pending": 0, "in_progress": 0, "done": 0, "failed": 0}
        with self._lock:
            for item in self._items.values():
                out[item.status] = out.get(item.status, 0) + 1
        return out

    def drained(self) -> bool:
        with self._lock:
            return all(
                self._items[i].status in ("done", "failed") for i in self._order
            ) if self._order else True
