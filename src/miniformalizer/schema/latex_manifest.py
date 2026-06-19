from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional

from .latex_statement import LatexStatement

@dataclass
class LatexManifest:


    src: str = ""
    title: str = ""
    authors: List[str] = field(default_factory=list)
    abstract: str = ""
    statements: List[LatexStatement] = field(default_factory=list)
    extraction_run_id: str = ""
    extractor_model: str = ""
    notes: str = ""
    unresolved_refs: List[str] = field(default_factory=list)

    def by_role(self, role: str) -> List[LatexStatement]:
        return [s for s in self.statements if s.role == role]

    def by_name(self, name: str) -> Optional[LatexStatement]:

        for s in self.statements:
            if s.name == name or name in s.extracted_latex_labels:
                return s
        return None

    by_label = by_name

    @property
    def preliminaries(self) -> List[LatexStatement]:
        return self.by_role("preliminary")

    @property
    def priors(self) -> List[LatexStatement]:
        return self.by_role("prior")

    @property
    def novels(self) -> List[LatexStatement]:
        return self.by_role("novel")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "src": self.src,
            "title": self.title,
            "authors": list(self.authors),
            "abstract": self.abstract,
            "statements": [s.to_dict() for s in self.statements],
            "extraction_run_id": self.extraction_run_id,
            "extractor_model": self.extractor_model,
            "notes": self.notes,
            "unresolved_refs": list(self.unresolved_refs),
        }

    def to_json(self, indent: int = 2, ensure_ascii: bool = False) -> str:
        return json.dumps(self.to_dict(), indent=indent, ensure_ascii=ensure_ascii)

    def save_to_json(self, file_path: str, indent: int = 2, ensure_ascii: bool = False) -> None:
        with open(file_path, "w", encoding="utf-8") as f:
            f.write(self.to_json(indent=indent, ensure_ascii=ensure_ascii))

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "LatexManifest":
        return cls(
            src=data.get("src", ""),
            title=data.get("title", ""),
            authors=list(data.get("authors", [])),
            abstract=data.get("abstract", ""),
            statements=[LatexStatement.from_dict(s) for s in data.get("statements", [])],
            extraction_run_id=data.get("extraction_run_id", ""),
            extractor_model=data.get("extractor_model", ""),
            notes=data.get("notes", ""),
            unresolved_refs=list(data.get("unresolved_refs", [])),
        )

    @classmethod
    def from_json(cls, json_str: str) -> "LatexManifest":
        return cls.from_dict(json.loads(json_str))

    @classmethod
    def from_json_file(cls, file_path: str) -> "LatexManifest":
        with open(file_path, "r", encoding="utf-8") as f:
            return cls.from_dict(json.load(f))
