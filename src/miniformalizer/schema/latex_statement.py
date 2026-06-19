from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Any, Dict, List, Literal, Optional, Union

from .shared import Context

Role = Literal["preliminary", "prior", "novel"]

DepKind = Literal["statement", "proof"]

@dataclass
class Dep:

    name: str
    kind: DepKind = "statement"

    def to_dict(self) -> Dict[str, Any]:
        return {"name": self.name, "kind": self.kind}

    @classmethod
    def from_dict(cls, data: Union[Dict[str, Any], str]) -> "Dep":

        if isinstance(data, str):
            return cls(name=data, kind="statement")
        name = data.get("name") or data.get("label") or ""
        return cls(name=name, kind=data.get("kind", "statement"))

@dataclass
class LatexStatement:

    src: str
    index: int
    name: str
    env: str
    number_components: List[int] = field(default_factory=list)
    extracted_latex_labels: List[str] = field(default_factory=list)
    context: Context = field(default_factory=Context)
    content: str = ""
    dependencies: List[Dep] = field(default_factory=list)
    proof: str = ""
    role: Optional[Role] = None
    role_rationale: str = ""
    citations: List[str] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "src": self.src,
            "index": self.index,
            "name": self.name,
            "env": self.env,
            "number_components": self.number_components,
            "extracted_latex_labels": self.extracted_latex_labels,
            "context": self.context.to_dict(),
            "content": self.content,
            "dependencies": [d.to_dict() for d in self.dependencies],
            "proof": self.proof,
            "role": self.role,
            "role_rationale": self.role_rationale,
            "citations": self.citations,
        }

    def to_json(self, indent: int = 2, ensure_ascii: bool = False) -> str:
        return json.dumps(self.to_dict(), indent=indent, ensure_ascii=ensure_ascii)

    def save_to_json(self, output_path: str, indent: int = 2, ensure_ascii: bool = False) -> None:
        with open(output_path, "w", encoding="utf-8") as f:
            f.write(self.to_json(indent=indent, ensure_ascii=ensure_ascii))

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "LatexStatement":
        context_data = data.get("context", {})

        name = data.get("name", data.get("label", ""))
        extracted_latex_labels = data.get(
            "extracted_latex_labels", data.get("extracted_labels", [])
        )
        return cls(
            src=data.get("src", ""),
            index=data.get("index", 0),
            name=name,
            env=data.get("env", ""),
            number_components=data.get("number_components", []),
            extracted_latex_labels=extracted_latex_labels,
            context=Context.from_dict(context_data) if context_data else Context(),
            content=data.get("content", ""),
            dependencies=[Dep.from_dict(d) for d in data.get("dependencies", [])],
            proof=data.get("proof", ""),
            role=data.get("role"),
            role_rationale=data.get("role_rationale", ""),
            citations=data.get("citations", []),
        )

    @classmethod
    def from_json(cls, json_str: str) -> "LatexStatement":
        return cls.from_dict(json.loads(json_str))

    @classmethod
    def from_json_file(cls, file_path: str) -> "LatexStatement":
        with open(file_path, "r", encoding="utf-8") as f:
            return cls.from_dict(json.load(f))

    def has_proof(self) -> bool:
        return bool(self.proof.strip())

    def is_proof_target(self) -> bool:
        proof_target_envs = {"theorem", "lemma", "proposition", "corollary",
                             "thm", "lem", "prop", "cor"}
        return self.env.lower() in proof_target_envs

    def get_full_label(self) -> str:
        return f"{self.src}: {self.name}"

    def get_context_path(self) -> str:
        parts = []
        if self.context.chapter:
            parts.append(f"Chapter {self.context.chapter_number}: {self.context.chapter}")
        if self.context.section:
            parts.append(f"Section {self.context.section_number}: {self.context.section}")
        if self.context.subsection:
            parts.append(f"Subsection {self.context.subsection_number}: {self.context.subsection}")
        return " / ".join(parts) if parts else "No context"
