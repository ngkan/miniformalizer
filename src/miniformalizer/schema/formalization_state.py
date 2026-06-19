from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Literal, Optional

Status = Literal[
    "pending",
    "sketched",
    "proving",
    "complete",
    "sorry_ok",
    "blocked",
]

@dataclass
class FormalizationState:

    label: str
    lean_name: str = ""
    file: str = ""
    status: Status = "pending"
    attempts: int = 0
    last_error: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return {
            "label": self.label,
            "lean_name": self.lean_name,
            "file": self.file,
            "status": self.status,
            "attempts": self.attempts,
            "last_error": self.last_error,
        }

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "FormalizationState":
        return cls(
            label=data["label"],
            lean_name=data.get("lean_name", ""),
            file=data.get("file", ""),
            status=data.get("status", "pending"),
            attempts=data.get("attempts", 0),
            last_error=data.get("last_error", ""),
        )

@dataclass
class StageState:

    project_dir: str
    manifest_path: str
    items: List[FormalizationState] = field(default_factory=list)

    def by_label(self, label: str) -> Optional[FormalizationState]:
        for it in self.items:
            if it.label == label:
                return it
        return None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "project_dir": self.project_dir,
            "manifest_path": self.manifest_path,
            "items": [it.to_dict() for it in self.items],
        }

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "StageState":
        return cls(
            project_dir=data.get("project_dir", ""),
            manifest_path=data.get("manifest_path", ""),
            items=[FormalizationState.from_dict(d) for d in data.get("items", [])],
        )

    def save(self, path: str | Path) -> None:
        Path(path).parent.mkdir(parents=True, exist_ok=True)
        Path(path).write_text(json.dumps(self.to_dict(), indent=2) + "\n", encoding="utf-8")

    @classmethod
    def load(cls, path: str | Path) -> "StageState":
        return cls.from_dict(json.loads(Path(path).read_text(encoding="utf-8")))
