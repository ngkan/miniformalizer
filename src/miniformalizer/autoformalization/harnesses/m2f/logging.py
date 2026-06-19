from __future__ import annotations

import json
import os
import tempfile
import uuid
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from ....schema.checkpoint import ProgressCheckpoint
from ....schema.history import HistoryRecord
from ....schema.metrics import MetricsEventRecord

def new_run_id() -> str:

    return uuid.uuid4().hex[:12]

class MetricsWriter:


    def __init__(self, path: str | Path, run_id: str) -> None:
        self._path = Path(path)
        self._path.parent.mkdir(parents=True, exist_ok=True)
        self.run_id = run_id
        self._verifier_calls = 0
        self._oracle_calls = 0

    def log(self, event: str, data: dict[str, Any] | None = None) -> None:

        rec = MetricsEventRecord.create(self.run_id, event, data or {})
        self._write(rec)

    def item_start(
        self,
        index: int,
        label: str,
        *,
        chapter: int | None = None,
        section: str | None = None,
        local_index: int | None = None,
    ) -> None:
        rec = MetricsEventRecord.item_start(
            self.run_id, index, label,
            chapter=chapter, section=section, local_index=local_index,
        )
        self._write(rec)

    def item_end(self, index: int, label: str, status: str) -> None:
        rec = MetricsEventRecord.item_end(self.run_id, index, label, status)
        self._write(rec)

    def lean_check(self, result: str, *, file_path: str | None = None) -> None:
        rec = MetricsEventRecord.lean_check(self.run_id, result, file_path=file_path)
        self._verifier_calls += 1
        self._write(rec)

    def oracle_call(self, *, agent: str | None = None) -> None:

        self._oracle_calls += 1
        self.log("oracle_call", {"agent": agent} if agent else {})

    def run_start(self, *, pipeline: str | None = None) -> None:
        rec = MetricsEventRecord.run_start(self.run_id, pipeline=pipeline)
        self._write(rec)

    def run_end(self, *, totals: dict[str, Any] | None = None) -> None:
        rec = MetricsEventRecord.run_end(self.run_id, totals=totals)
        self._write(rec)

    def total_verifier_calls(self) -> int:
        return self._verifier_calls

    def total_oracle_calls(self) -> int:
        return self._oracle_calls

    def _write(self, record: MetricsEventRecord) -> None:
        with open(self._path, "a", encoding="utf-8") as f:
            f.write(record.to_json() + "\n")

class HistoryWriter:


    def __init__(self, path: str | Path, run_id: str) -> None:
        self._path = Path(path)
        self._path.parent.mkdir(parents=True, exist_ok=True)
        self._path.touch()
        self.run_id = run_id

    def append(
        self,
        *,
        pipeline: str,
        lean_file: str,
        task_id: str,
        kind: str,
        payload: dict[str, Any] | None = None,
        summary: str | None = None,
        log_path: str | None = None,
    ) -> None:

        rec = HistoryRecord.create(
            pipeline=pipeline,
            run_id=self.run_id,
            lean_file=lean_file,
            task_id=task_id,
            kind=kind,
            payload_data=payload or {},
            summary=summary,
            log_path=log_path,
        )
        with open(self._path, "a", encoding="utf-8") as f:
            f.write(rec.to_json() + "\n")

    def recent_for_target(self, task_id: str, window: int = 5) -> list[dict[str, Any]]:

        if not self._path.exists():
            return []
        lines: list[str] = []
        with open(self._path, encoding="utf-8") as f:
            for line in f:
                lines.append(line.strip())
            if not lines:
                return []

        matches: list[dict[str, Any]] = []
        for line in reversed(lines):
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                continue
            if obj.get("task_id") == task_id:
                matches.append(obj)
                if len(matches) >= window:
                    break
        matches.reverse()
        return matches

def _snapshot_lean_files(project_dir: Path) -> dict[str, str]:

    snapshot: dict[str, str] = {}
    for p in sorted(project_dir.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        try:
            snapshot[str(p.relative_to(project_dir))] = p.read_text(encoding="utf-8")
        except OSError:
            pass
    return snapshot

class CheckpointManager:


    def __init__(self, path: str | Path, project_dir: str | Path | None = None) -> None:
        self._path = Path(path)
        self._project_dir = Path(project_dir) if project_dir else None

    def read(self) -> int:

        if not self._path.exists():
            return 0
        cp = ProgressCheckpoint.from_json_file(str(self._path))
        return cp.next_index or cp.next_file_index or 0

    def write(self, next_index: int) -> None:

        project_files: dict[str, str] | None = None
        if self._project_dir and self._project_dir.exists():
            project_files = _snapshot_lean_files(self._project_dir)
        cp = ProgressCheckpoint.for_item_pipeline(next_index, project_files=project_files)
        self._path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self._path.with_suffix(self._path.suffix + ".tmp")
        tmp.write_text(cp.to_json(), encoding="utf-8")
        os.replace(str(tmp), str(self._path))

    def restore(self) -> None:

        if not self._path.exists() or self._project_dir is None:
            return
        cp = ProgressCheckpoint.from_json_file(str(self._path))
        if not cp.project_files:
            return
        for rel_path, content in cp.project_files.items():
            target = self._project_dir / rel_path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content, encoding="utf-8")

_TOKEN_FOOTER_MARKER = "── tokens:"

class ModelCallLogger:


    def __init__(self, base_dir: str | Path) -> None:
        self._base = Path(base_dir)
        self._base.mkdir(parents=True, exist_ok=True)

    def log_call(
        self,
        agent_name: str,
        prompt: str,
        stdout: str = "",
        stderr: str = "",
        tokens: int | None = None,
    ) -> Path:

        ts = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S")
        slug = agent_name.replace(" ", "_").lower()
        call_dir = self._base / f"{ts}_{slug}_{uuid.uuid4().hex[:6]}"
        call_dir.mkdir(parents=True, exist_ok=True)

        (call_dir / "prompt.txt").write_text(prompt, encoding="utf-8")
        if stdout:
            (call_dir / "stdout.txt").write_text(stdout, encoding="utf-8")
        if stderr:
            (call_dir / "stderr.txt").write_text(stderr, encoding="utf-8")

        footer = f"{_TOKEN_FOOTER_MARKER} {tokens}\n" if tokens is not None else ""
        (call_dir / "meta.json").write_text(
            json.dumps({
                "agent": agent_name,
                "timestamp": ts,
                "tokens": tokens,
            }, indent=2) + "\n",
            encoding="utf-8",
        )

        return call_dir

    @staticmethod
    def parse_token_footer(log_path: str | Path) -> int | None:

        try:
            text = Path(log_path).read_text(encoding="utf-8")
        except OSError:
            return None
        for line in reversed(text.splitlines()):
            stripped = line.strip()
            if stripped.startswith(_TOKEN_FOOTER_MARKER):
                try:
                    return int(stripped[len(_TOKEN_FOOTER_MARKER):].strip())
                except ValueError:
                    return None
        return None
