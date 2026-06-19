from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Optional, Dict, Any
from datetime import datetime, timezone

@dataclass
class FileSnapshot:

    exists: bool = False
    size: Optional[int] = None
    line_count: Optional[int] = None

    def to_dict(self) -> Dict[str, Any]:

        result = {"exists": self.exists}
        if self.exists:
            if self.size is not None:
                result["size"] = self.size
            if self.line_count is not None:
                result["line_count"] = self.line_count
        return result

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'FileSnapshot':

        return cls(
            exists=data.get("exists", False),
            size=data.get("size"),
            line_count=data.get("line_count")
        )

@dataclass
class MetricsEventData:

    data: Dict[str, Any] = field(default_factory=dict)

    def get(self, key: str, default: Any = None) -> Any:

        return self.data.get(key, default)

    def to_dict(self) -> Dict[str, Any]:

        return self.data

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'MetricsEventData':

        return cls(data=data)

@dataclass
class MetricsEventRecord:

    ts: str
    run_id: str
    event: str
    data: MetricsEventData = field(default_factory=MetricsEventData)

    def to_dict(self) -> Dict[str, Any]:

        return {
            "ts": self.ts,
            "run_id": self.run_id,
            "event": self.event,
            "data": self.data.to_dict()
        }

    def to_json(self, indent: Optional[int] = None, ensure_ascii: bool = False) -> str:

        return json.dumps(self.to_dict(), indent=indent, ensure_ascii=ensure_ascii)

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'MetricsEventRecord':

        return cls(
            ts=data.get("ts", ""),
            run_id=data.get("run_id", ""),
            event=data.get("event", ""),
            data=MetricsEventData.from_dict(data.get("data", {}))
        )

    @classmethod
    def from_json(cls, json_str: str) -> 'MetricsEventRecord':

        data = json.loads(json_str)
        return cls.from_dict(data)

    @classmethod
    def create(cls, run_id: str, event: str,
               event_data: Dict[str, Any]) -> 'MetricsEventRecord':

        return cls(
            ts=datetime.now(timezone.utc).isoformat(),
            run_id=run_id,
            event=event,
            data=MetricsEventData(data=event_data)
        )

    @classmethod
    def item_start(cls, run_id: str, index: int, label: str,
                   chapter: Optional[int] = None,
                   section: Optional[str] = None,
                   local_index: Optional[int] = None) -> 'MetricsEventRecord':

        data = {"index": index, "label": label}
        if chapter is not None:
            data["chapter"] = chapter
        if section is not None:
            data["section"] = section
        if local_index is not None:
            data["local_index"] = local_index
        return cls.create(run_id, "item_start", data)

    @classmethod
    def item_end(cls, run_id: str, index: int, label: str,
                 status: str) -> 'MetricsEventRecord':

        return cls.create(run_id, "item_end", {
            "index": index,
            "label": label,
            "status": status
        })

    @classmethod
    def lean_check(cls, run_id: str, result: str,
                   file_path: Optional[str] = None) -> 'MetricsEventRecord':

        data = {"result": result}
        if file_path is not None:
            data["file"] = file_path
        return cls.create(run_id, "lean_check", data)

    @classmethod
    def run_start(cls, run_id: str,
                  pipeline: Optional[str] = None) -> 'MetricsEventRecord':

        data = {}
        if pipeline is not None:
            data["pipeline"] = pipeline
        return cls.create(run_id, "run_start", data)

    @classmethod
    def run_end(cls, run_id: str,
                totals: Optional[Dict[str, Any]] = None) -> 'MetricsEventRecord':

        data = totals if totals else {}
        return cls.create(run_id, "run_end", data)
