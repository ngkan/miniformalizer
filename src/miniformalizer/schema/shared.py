from __future__ import annotations

import json
from dataclasses import dataclass, asdict
from typing import Optional, Dict, Any

@dataclass
class Context:

    chapter_number: Optional[int] = None
    chapter: str = ""
    section_number: Optional[str] = None
    section: str = ""
    subsection_number: Optional[str] = None
    subsection: str = ""

    def to_dict(self) -> Dict[str, Any]:

        return asdict(self)

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> Context:

        return cls(
            chapter_number=data.get("chapter_number"),
            chapter=data.get("chapter", ""),
            section_number=data.get("section_number"),
            section=data.get("section", ""),
            subsection_number=data.get("subsection_number"),
            subsection=data.get("subsection", "")
        )
