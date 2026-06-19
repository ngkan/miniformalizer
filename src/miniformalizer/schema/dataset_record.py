from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Optional, List, Dict, Any

from .shared import Context

@dataclass
class DatasetRecord:

    index: int
    label: str
    env: str
    number_components: List[int] = field(default_factory=list)
    extracted_labels: List[str] = field(default_factory=list)
    context: Context = field(default_factory=Context)
    content: str = ""
    dependencies: List[str] = field(default_factory=list)
    proof: str = ""
    citations: List[str] = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:

        return {
            "index": self.index,
            "label": self.label,
            "env": self.env,
            "number_components": self.number_components,
            "extracted_labels": self.extracted_labels,
            "context": self.context.to_dict(),
            "content": self.content,
            "dependencies": self.dependencies,
            "proof": self.proof,
            "citations": self.citations,
        }

    def to_json(self, indent: int = 2, ensure_ascii: bool = False) -> str:

        return json.dumps(self.to_dict(), indent=indent, ensure_ascii=ensure_ascii)

    def save_to_json(self, file_path: str, indent: int = 2, ensure_ascii: bool = False) -> None:

        with open(file_path, 'w', encoding='utf-8') as f:
            f.write(self.to_json(indent=indent, ensure_ascii=ensure_ascii))

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'DatasetRecord':

        context_data = data.get("context", {})
        return cls(
            index=data.get("index", 0),
            label=data.get("label", ""),
            env=data.get("env", ""),
            number_components=data.get("number_components", []),
            extracted_labels=data.get("extracted_labels", []),
            context=Context.from_dict(context_data) if context_data else Context(),
            content=data.get("content", ""),
            dependencies=data.get("dependencies", []),
            proof=data.get("proof", ""),
            citations=data.get("citations", []),
        )

    @classmethod
    def from_json(cls, json_str: str) -> 'DatasetRecord':

        data = json.loads(json_str)
        return cls.from_dict(data)

    @classmethod
    def from_json_file(cls, file_path: str) -> 'DatasetRecord':

        with open(file_path, 'r', encoding='utf-8') as f:
            data = json.load(f)
        return cls.from_dict(data)

    def is_proof_target(self) -> bool:

        proof_target_envs = {"theorem", "lemma", "proposition", "corollary",
                             "thm", "lem", "prop", "cor"}
        is_proof_env = self.env in proof_target_envs
        return bool(self.proof.strip()) and is_proof_env
