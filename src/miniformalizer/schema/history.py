from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Optional, Dict, Any
from datetime import datetime, timezone

@dataclass
class HistoryPayload:

    data: Dict[str, Any] = field(default_factory=dict)

    def get(self, key: str, default: Any = None) -> Any:

        return self.data.get(key, default)

    def to_dict(self) -> Dict[str, Any]:

        return self.data

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'HistoryPayload':

        return cls(data=data)

@dataclass
class HistoryRecord:

    ts: str
    pipeline: str
    run_id: str
    lean_file: str
    task_id: str
    kind: str
    payload: HistoryPayload = field(default_factory=HistoryPayload)
    summary: Optional[str] = None
    log_path: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:

        result = {
            "ts": self.ts,
            "pipeline": self.pipeline,
            "run_id": self.run_id,
            "lean_file": self.lean_file,
            "task_id": self.task_id,
            "kind": self.kind,
            "payload": self.payload.to_dict()
        }
        if self.summary is not None:
            result["summary"] = self.summary
        if self.log_path is not None:
            result["log_path"] = self.log_path
        return result

    def to_json(self, indent: Optional[int] = None, ensure_ascii: bool = False) -> str:

        return json.dumps(self.to_dict(), indent=indent, ensure_ascii=ensure_ascii)

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'HistoryRecord':

        return cls(
            ts=data.get("ts", ""),
            pipeline=data.get("pipeline", ""),
            run_id=data.get("run_id", ""),
            lean_file=data.get("lean_file", ""),
            task_id=data.get("task_id", ""),
            kind=data.get("kind", ""),
            payload=HistoryPayload.from_dict(data.get("payload", {})),
            summary=data.get("summary"),
            log_path=data.get("log_path")
        )

    @classmethod
    def from_json(cls, json_str: str) -> 'HistoryRecord':

        data = json.loads(json_str)
        return cls.from_dict(data)

    @classmethod
    def create(cls, pipeline: str, run_id: str, lean_file: str,
               task_id: str, kind: str, payload_data: Dict[str, Any],
               summary: Optional[str] = None,
               log_path: Optional[str] = None) -> 'HistoryRecord':

        return cls(
            ts=datetime.now(timezone.utc).isoformat(),
            pipeline=pipeline,
            run_id=run_id,
            lean_file=lean_file,
            task_id=task_id,
            kind=kind,
            payload=HistoryPayload(data=payload_data),
            summary=summary,
            log_path=log_path
        )
