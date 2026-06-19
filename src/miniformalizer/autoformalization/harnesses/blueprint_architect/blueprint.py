from __future__ import annotations

import re
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Iterable, Literal, Mapping

_BEGIN_RE = re.compile(r"\\begin\{(\w+)\}(?:\[(.*?)\])?")
_USES_RE = re.compile(r"\\uses\{([^}]*)\}")
_LABEL_RE = re.compile(r"\\label\{([^}]*)\}")
_LEAN_RE = re.compile(r"\\lean\{([^}]*)\}")
_DISCUSSION_RE = re.compile(r"\\discussion\{(\d+)\}")
_AT_RE = re.compile(r"%\s*at\s+(.+):(\d+)\.(\d+)-(\d+)\.(\d+)\s*$", re.MULTILINE)

_META_LINE_RE = re.compile(
    r"^\s*(?:\\(?:uses|label|lean|leanok|notready|discussion)\b|%)"
)

def _split_csv(s: str) -> list[str]:
    return [x.strip() for x in s.split(",") if x.strip()]

@dataclass
class Diagnosis:


    status: Literal["statement_wrong", "proof_too_hard"]
    reason: str = ""
    suggested_lemmas: list[str] = field(default_factory=list)
    counterexample: str = ""

    def as_dict(self) -> dict:
        return {
            "status": self.status,
            "reason": self.reason,
            "suggested_lemmas": self.suggested_lemmas,
            "counterexample": self.counterexample,
        }

    @classmethod
    def from_dict(cls, d: dict) -> "Diagnosis":
        return cls(
            status=d.get("status", "proof_too_hard"),
            reason=d.get("reason", ""),
            suggested_lemmas=list(d.get("suggested_lemmas", []) or []),
            counterexample=d.get("counterexample", ""),
        )

@dataclass(frozen=True)
class SourceSpan:


    file: str
    start_line: int
    start_col: int
    end_line: int
    end_col: int

    def slice(self, text: str) -> str:

        lines = text.splitlines()
        return "\n".join(lines[self.start_line - 1 : self.end_line])

class NodeStatus(str, Enum):


    PROVEN = "proven"
    UNPROVEN = "unproven"
    NOT_READY = "not_ready"

@dataclass
class Node:


    label: str
    lean_names: list[str]
    env: str
    statement_text: str = ""
    statement_uses: list[str] = field(default_factory=list)
    statement_leanok: bool = False
    has_proof: bool = False
    proof_text: str = ""
    proof_uses: list[str] = field(default_factory=list)
    proof_leanok: bool = False
    not_ready: bool = False
    title: str | None = None
    discussion: int | None = None
    span: SourceSpan | None = None
    diagnosis: Diagnosis | None = None

    @property
    def deps(self) -> list[str]:

        seen: dict[str, None] = {}
        for d in (*self.statement_uses, *self.proof_uses):
            seen.setdefault(d, None)
        return list(seen)

    @property
    def status(self) -> NodeStatus:

        if self.not_ready:
            return NodeStatus.NOT_READY
        if self.proof_leanok if self.has_proof else self.statement_leanok:
            return NodeStatus.PROVEN
        return NodeStatus.UNPROVEN

    @property
    def is_proven(self) -> bool:

        return self.status == NodeStatus.PROVEN

    @property
    def is_unproven(self) -> bool:

        return self.status == NodeStatus.UNPROVEN

    @property
    def statement_ready(self) -> bool:

        return self.statement_leanok and not self.not_ready

@dataclass
class Blueprint:


    nodes: list[Node]
    main_label: str | None = None

    def by_label(self, label: str) -> Node | None:
        return next((n for n in self.nodes if n.label == label), None)

    def by_lean_name(self, name: str) -> Node | None:
        return next((n for n in self.nodes if name in n.lean_names), None)

    def main(self) -> Node | None:
        if self.main_label is not None:
            hit = self.by_label(self.main_label)
            if hit is not None:
                return hit
        return self.nodes[-1] if self.nodes else None

    def unproven(self) -> list[Node]:

        return [n for n in self.nodes if n.status == NodeStatus.UNPROVEN]

    def all_proven(self) -> bool:
        return bool(self.nodes) and all(n.is_proven for n in self.nodes)

    def topo_order(self) -> list[str] | None:

        labels = {n.label for n in self.nodes}
        indeg = {n.label: 0 for n in self.nodes}
        adj: dict[str, list[str]] = {n.label: [] for n in self.nodes}
        for n in self.nodes:
            for d in n.deps:
                if d in labels:
                    adj[d].append(n.label)
                    indeg[n.label] += 1
        queue = [m for m, d in indeg.items() if d == 0]
        order: list[str] = []
        while queue:
            cur = queue.pop()
            order.append(cur)
            for nxt in adj[cur]:
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    queue.append(nxt)
        return order if len(order) == len(self.nodes) else None

    def reachable_from_main(self) -> set[str]:
        main = self.main()
        if main is None:
            return set()
        labels = {n.label for n in self.nodes}
        seen: set[str] = set()
        stack = [main.label]
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            node = self.by_label(cur)
            if node is None:
                continue
            stack.extend(d for d in node.deps if d in labels)
        return seen

    def deps_closure(self, label: str) -> set[str]:

        labels = {n.label for n in self.nodes}
        seen: set[str] = set()
        start = self.by_label(label)
        stack = list(start.deps) if start is not None else []
        while stack:
            cur = stack.pop()
            if cur in seen or cur not in labels:
                continue
            seen.add(cur)
            node = self.by_label(cur)
            if node is not None:
                stack.extend(d for d in node.deps if d not in seen)
        return seen

    def validate_structure(self) -> list[str]:

        problems: list[str] = []
        if not self.nodes:
            return ["blueprint has no nodes"]
        counts: dict[str, int] = {}
        for n in self.nodes:
            counts[n.label] = counts.get(n.label, 0) + 1
        dupes = [label for label, count in counts.items() if count > 1]
        if dupes:
            problems.append("duplicate node labels: " + ", ".join(sorted(dupes)))
        if self.topo_order() is None:
            problems.append("dependency graph has a cycle")
        if self.main() is None:
            problems.append("no main node")
        else:
            reachable = self.reachable_from_main()
            orphans = [n.label for n in self.nodes if n.label not in reachable]
            if orphans:
                problems.append("nodes unreachable from main: " + ", ".join(orphans))
        return problems

    @classmethod
    def from_export(
        cls, build_dir: str | Path, *, main_label: str | None = None
    ) -> "Blueprint":

        root = Path(build_dir)
        artifacts = sorted(root.glob("blueprint/**/*.artifacts/*.tex"))
        nodes: list[Node] = []
        for art in artifacts:
            node = _parse_artifact(art.read_text())
            if node is not None:
                nodes.append(node)
        return cls(nodes=nodes, main_label=main_label)

    @classmethod
    def from_artifacts(
        cls, texts: list[str], *, main_label: str | None = None
    ) -> "Blueprint":

        nodes = [n for t in texts if (n := _parse_artifact(t)) is not None]
        return cls(nodes=nodes, main_label=main_label)

    def locate_in_source(
        self,
        node: Node | str,
        files: Mapping[str | Path, str] | Iterable[str | Path] | None = None,
    ) -> str | None:

        hit = self.by_label(node) if isinstance(node, str) else node
        if hit is None or hit.span is None:
            return None
        return locate_in_source(hit, files)

def locate_in_source(
    node: Node,
    files: Mapping[str | Path, str] | Iterable[str | Path] | None = None,
) -> str | None:

    if node.span is None:
        return None
    target = Path(node.span.file)
    text: str | None = None
    if files is None:
        if target.exists():
            text = target.read_text()
    elif isinstance(files, Mapping):
        for path, body in files.items():
            if Path(path) == target:
                text = body
                break
    else:
        for path in files:
            p = Path(path)
            if p == target:
                text = p.read_text()
                break
    return node.span.slice(text) if text is not None else None

def _env_blocks(text: str) -> list[tuple[str, str | None, str]]:

    blocks: list[tuple[str, str | None, str]] = []
    pos = 0
    while True:
        m = _BEGIN_RE.search(text, pos)
        if m is None:
            break
        env, title = m.group(1), m.group(2)
        end = text.find(f"\\end{{{env}}}", m.end())
        if end == -1:
            break
        body = text[m.end() : end]
        blocks.append((env, title, body))
        pos = end + len(f"\\end{{{env}}}")
    return blocks

def _clean_text(body: str) -> str:

    kept = [ln for ln in body.splitlines() if not _META_LINE_RE.match(ln)]
    return "\n".join(kept).strip()

def _parse_artifact(text: str) -> Node | None:
    blocks = _env_blocks(text)
    if not blocks:
        return None

    stmt = next(((e, t, b) for (e, t, b) in blocks if e != "proof"), None)
    if stmt is None:
        return None
    env, title, sbody = stmt
    proof = next(((e, t, b) for (e, t, b) in blocks if e == "proof"), None)

    label_m = _LABEL_RE.search(sbody)
    if label_m is None:
        return None
    label = label_m.group(1)
    lean_m = _LEAN_RE.search(sbody)
    lean_names = _split_csv(lean_m.group(1)) if lean_m else []

    stmt_uses_m = _USES_RE.search(sbody)
    statement_uses = _split_csv(stmt_uses_m.group(1)) if stmt_uses_m else []

    span = None
    at_m = _AT_RE.search(sbody)
    if at_m:
        span = SourceSpan(
            file=at_m.group(1),
            start_line=int(at_m.group(2)),
            start_col=int(at_m.group(3)),
            end_line=int(at_m.group(4)),
            end_col=int(at_m.group(5)),
        )

    disc_m = _DISCUSSION_RE.search(sbody)

    node = Node(
        label=label,
        lean_names=lean_names,
        env=env,
        title=title,
        statement_text=_clean_text(sbody),
        statement_uses=statement_uses,
        statement_leanok="\\leanok" in sbody,
        not_ready="\\notready" in sbody,
        discussion=int(disc_m.group(1)) if disc_m else None,
        span=span,
    )
    if proof is not None:
        pbody = proof[2]
        puses_m = _USES_RE.search(pbody)
        node.has_proof = True
        node.proof_text = _clean_text(pbody)
        node.proof_uses = _split_csv(puses_m.group(1)) if puses_m else []
        node.proof_leanok = "\\leanok" in pbody
    return node
