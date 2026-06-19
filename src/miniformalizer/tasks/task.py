from __future__ import annotations

import json
import os
import signal
import threading
import time
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Optional

VALID_STATUSES = {"queued", "running", "complete", "failed", "cancelled"}

@dataclass
class Task:
    id: str
    workflow: str
    target: str
    status: str = "queued"
    progress: str = ""
    status_detail: Optional[str] = None
    error: Optional[str] = None
    start_time: Optional[float] = None
    end_time: Optional[float] = None
    pid: Optional[int] = None
    agent: str = ""
    events: list[str] = field(default_factory=list)

def _fmt_time(ts: Optional[float]) -> Optional[str]:
    if ts is None:
        return None
    return datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")

def _task_to_dict(task: Task) -> dict:
    d = asdict(task)
    d["start_time"] = _fmt_time(task.start_time)
    d["end_time"] = _fmt_time(task.end_time)
    return d

class Registry:


    _MAX_EVENTS_PER_TASK = 500

    def __init__(self, state_path: Path) -> None:
        self.state_path = state_path
        self.tasks: dict[str, Task] = {}
        self.lock = threading.Lock()

    def load_if_exists(self) -> None:
        if not self.state_path.exists():
            return
        try:
            raw = json.loads(self.state_path.read_text())
        except (OSError, json.JSONDecodeError):
            return
        with self.lock:
            self.tasks = {}
            for tid, d in raw.items():

                d.setdefault("events", [])
                self.tasks[tid] = Task(**d)

    def _snapshot_locked(self) -> None:

        self.state_path.parent.mkdir(exist_ok=True)
        tmp = self.state_path.with_suffix(".tmp")
        tmp.write_text(
            json.dumps({k: _task_to_dict(v) for k, v in self.tasks.items()}, indent=2)
        )
        os.replace(tmp, self.state_path)

    @property
    def history_path(self) -> Path:
        return self.state_path.with_name("task_history.jsonl")

    def log_history(self, task_id: str, event: str) -> None:

        task = self.get(task_id)
        if task is None:
            return
        entry: dict = {
            "ts": datetime.now(timezone.utc).isoformat(),
            "task_id": task.id,
            "event": event,
            "workflow": task.workflow,
            "target": task.target,
            "agent": task.agent,
        }
        if event in ("completed", "failed", "cancelled"):
            entry["start_time"] = task.start_time
            entry["end_time"] = task.end_time
            if task.start_time is not None and task.end_time is not None:
                entry["duration_s"] = round(task.end_time - task.start_time, 3)
        if event == "failed" and task.error:
            entry["error"] = task.error
        self.history_path.parent.mkdir(exist_ok=True)
        with open(self.history_path, "a") as fh:
            fh.write(json.dumps(entry, ensure_ascii=False) + "\n")

    def new(self, workflow: str, target: str) -> Task:
        with self.lock:

            n = 1 + max(
                (int(t.id.split("-")[1]) for t in self.tasks.values()
                 if t.id.startswith("t-") and t.id[2:].isdigit()),
                default=0,
            )
            task = Task(id=f"t-{n:03d}", workflow=workflow, target=target)
            self.tasks[task.id] = task
            self._snapshot_locked()
            return task

    def update(self, task_id: str, **fields) -> None:
        with self.lock:
            task = self.tasks.get(task_id)
            if task is None:
                return
            for k, v in fields.items():
                if hasattr(task, k):
                    setattr(task, k, v)
            self._snapshot_locked()

    def append_event(self, task_id: str, line: str) -> None:
        with self.lock:
            task = self.tasks.get(task_id)
            if task is None:
                return
            task.events.append(line)
            if len(task.events) > self._MAX_EVENTS_PER_TASK:
                task.events = task.events[-self._MAX_EVENTS_PER_TASK:]
            self._snapshot_locked()

    def get(self, task_id: str) -> Optional[Task]:
        with self.lock:
            return self.tasks.get(task_id)

    def list(self) -> list[Task]:
        with self.lock:
            return list(self.tasks.values())

    def counts(self) -> dict[str, int]:
        out: dict[str, int] = {s: 0 for s in VALID_STATUSES}
        with self.lock:
            for t in self.tasks.values():
                out[t.status] = out.get(t.status, 0) + 1
        return out

    def cancel(self, task_id: str) -> bool:

        with self.lock:
            task = self.tasks.get(task_id)
            if task is None:
                return False
            if task.status in ("complete", "failed", "cancelled"):
                return False
            task.status = "cancelled"
            task.end_time = time.time()
            pid = task.pid
            self._snapshot_locked()

        self.log_history(task_id, "cancelled")

        if pid is not None:
            try:
                os.kill(pid, signal.SIGTERM)
            except (ProcessLookupError, PermissionError):
                pass
        return True
