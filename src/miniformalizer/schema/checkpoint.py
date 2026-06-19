from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Optional, Dict

@dataclass
class ProgressCheckpoint:

    next_index: Optional[int] = None
    next_file_index: Optional[int] = None
    project_files: Optional[Dict[str, str]] = field(default=None, compare=False)

    def __post_init__(self):

        cursors_set = sum([
            self.next_index is not None,
            self.next_file_index is not None
        ])
        if cursors_set == 0:
            raise ValueError("At least one cursor (next_index or next_file_index) must be set")
        if cursors_set > 1:
            raise ValueError("Only one cursor (next_index or next_file_index) should be set")

    def to_dict(self) -> Dict:

        if self.next_index is not None:
            d: Dict = {"next_index": self.next_index}
        elif self.next_file_index is not None:
            d = {"next_file_index": self.next_file_index}
        else:
            d = {}
        if self.project_files is not None:
            d["project_files"] = self.project_files
        return d

    def to_json(self, indent: int = 2, ensure_ascii: bool = False) -> str:

        return json.dumps(self.to_dict(), indent=indent, ensure_ascii=ensure_ascii)

    def save_to_json(self, file_path: str, indent: int = 2, ensure_ascii: bool = False) -> None:

        with open(file_path, 'w', encoding='utf-8') as f:
            f.write(self.to_json(indent=indent, ensure_ascii=ensure_ascii))

    @classmethod
    def from_dict(cls, data: Dict) -> 'ProgressCheckpoint':

        project_files = data.get("project_files")
        if "next_index" in data:
            return cls(next_index=data["next_index"], project_files=project_files)
        elif "next_file_index" in data:
            return cls(next_file_index=data["next_file_index"], project_files=project_files)
        raise ValueError("Checkpoint must contain next_index or next_file_index")

    @classmethod
    def from_json(cls, json_str: str) -> 'ProgressCheckpoint':

        data = json.loads(json_str)
        return cls.from_dict(data)

    @classmethod
    def from_json_file(cls, file_path: str) -> 'ProgressCheckpoint':

        with open(file_path, 'r', encoding='utf-8') as f:
            data = json.load(f)
        return cls.from_dict(data)

    @classmethod
    def for_item_pipeline(
        cls,
        next_index: int,
        project_files: Optional[Dict[str, str]] = None,
    ) -> 'ProgressCheckpoint':

        return cls(next_index=next_index, project_files=project_files)

    @classmethod
    def for_file_pipeline(
        cls,
        next_file_index: int,
        project_files: Optional[Dict[str, str]] = None,
    ) -> 'ProgressCheckpoint':

        return cls(next_file_index=next_file_index, project_files=project_files)
