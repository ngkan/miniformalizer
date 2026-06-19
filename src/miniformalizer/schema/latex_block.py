from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional

STRUCTURAL_KINDS = frozenset({
    "document", "part", "chapter", "section", "subsection",
    "subsubsection", "paragraph_heading",
})

THEOREM_LIKE_KINDS = frozenset({
    "theorem", "lemma", "proposition", "corollary",
    "definition", "example", "remark",
    "conjecture", "axiom", "assumption",
    "claim", "observation", "property", "question",
})

PROOF_TARGET_KINDS = frozenset({
    "theorem", "lemma", "proposition", "corollary",
    "claim", "observation", "property",
})

@dataclass
class LatexBlock:


    index: int
    kind: str

    content: str = ""
    cleaned_content: str = ""

    start_pos: int = 0
    end_pos: int = 0
    source_file: str = ""

    label: Optional[str] = None
    extracted_labels: List[str] = field(default_factory=list)

    number: Optional[str] = None
    number_components: List[int] = field(default_factory=list)
    shared_counter: Optional[str] = None
    in_appendix: bool = False

    section_index: Optional[int] = None
    section_path: List[str] = field(default_factory=list)

    depth: Optional[int] = None
    parent_index: Optional[int] = None
    children: List[int] = field(default_factory=list)

    dependencies: List[str] = field(default_factory=list)
    citations: List[str] = field(default_factory=list)

    proof: Optional[str] = None
    proof_block_index: Optional[int] = None
    items: Optional[List[str]] = None
    caption: Optional[str] = None
    restate_macro: Optional[str] = None
    score: Optional[int] = None
    reasons: Optional[List[str]] = None

    def is_structural(self) -> bool:
        return self.kind in STRUCTURAL_KINDS

    def is_theorem_like(self) -> bool:
        return self.kind in THEOREM_LIKE_KINDS

    def is_proof_target(self) -> bool:
        return self.kind in PROOF_TARGET_KINDS

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "index": self.index,
            "kind": self.kind,
            "content": self.content,
            "cleaned_content": self.cleaned_content,
            "start_pos": self.start_pos,
            "end_pos": self.end_pos,
            "source_file": self.source_file,
            "label": self.label,
            "extracted_labels": list(self.extracted_labels),
            "number": self.number,
            "number_components": list(self.number_components),
            "shared_counter": self.shared_counter,
            "in_appendix": self.in_appendix,
            "section_index": self.section_index,
            "section_path": list(self.section_path),
            "depth": self.depth,
            "parent_index": self.parent_index,
            "children": list(self.children),
            "dependencies": list(self.dependencies),
            "citations": list(self.citations),
        }

        if self.proof is not None:
            d["proof"] = self.proof
        if self.proof_block_index is not None:
            d["proof_block_index"] = self.proof_block_index
        if self.items is not None:
            d["items"] = list(self.items)
        if self.caption is not None:
            d["caption"] = self.caption
        if self.restate_macro is not None:
            d["restate_macro"] = self.restate_macro
        if self.score is not None:
            d["score"] = self.score
        if self.reasons is not None:
            d["reasons"] = list(self.reasons)
        return d

    def to_json(self, indent: int = 2, ensure_ascii: bool = False) -> str:
        return json.dumps(self.to_dict(), indent=indent, ensure_ascii=ensure_ascii)

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "LatexBlock":
        return cls(
            index=data["index"],
            kind=data["kind"],
            content=data.get("content", ""),
            cleaned_content=data.get("cleaned_content", ""),
            start_pos=data.get("start_pos", 0),
            end_pos=data.get("end_pos", 0),
            source_file=data.get("source_file", ""),
            label=data.get("label"),
            extracted_labels=list(data.get("extracted_labels", [])),
            number=data.get("number"),
            number_components=list(data.get("number_components", [])),
            shared_counter=data.get("shared_counter"),
            in_appendix=data.get("in_appendix", False),
            section_index=data.get("section_index"),
            section_path=list(data.get("section_path", [])),
            depth=data.get("depth"),
            parent_index=data.get("parent_index"),
            children=list(data.get("children", [])),
            dependencies=list(data.get("dependencies", [])),
            citations=list(data.get("citations", [])),
            proof=data.get("proof"),
            proof_block_index=data.get("proof_block_index"),
            items=list(data["items"]) if "items" in data and data["items"] is not None else None,
            caption=data.get("caption"),
            restate_macro=data.get("restate_macro"),
            score=data.get("score"),
            reasons=list(data["reasons"]) if "reasons" in data and data["reasons"] is not None else None,
        )

    @classmethod
    def from_json(cls, json_str: str) -> "LatexBlock":
        return cls.from_dict(json.loads(json_str))
