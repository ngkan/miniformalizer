from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from ..blueprint_architect.verify import (
    _namespace_at,
    _full_name,
    block_lean_name,
    verify_blueprint,
)

_NODE_HEADER = re.compile(r"(?m)^[ \t]*--[ \t]*@node\b")
_BLOCK_BOUNDARY = re.compile(r"(?m)^(?=[ \t]*--[ \t]*@node\b)")

_TAG_NODE = re.compile(r"(?m)^[ \t]*--[ \t]*@node:?[ \t]*(.*)$")
_TAG_NEEDS = re.compile(r"(?m)^[ \t]*--[ \t]*@needs:?[ \t]*(.*)$")
_TAG_SKETCH = re.compile(r"(?m)^[ \t]*--[ \t]*@sketch:?[ \t]*(.*)$")
_TAG_GOAL = re.compile(r"(?m)^[ \t]*--[ \t]*@goal\b")

@dataclass
class Node:


    label: str
    lean_name: str
    deps: list[str] = field(default_factory=list)
    sketch: str = ""
    is_goal: bool = False
    block: str = ""
    solved: bool = False

def _parse_header(block: str) -> tuple[str, list[str], str, bool]:

    m = _TAG_NODE.search(block)
    label = (m.group(1).strip() if m else "") or ""
    needs_m = _TAG_NEEDS.search(block)
    needs = (
        [s.strip() for s in needs_m.group(1).split(",") if s.strip()]
        if needs_m
        else []
    )
    sketch_m = _TAG_SKETCH.search(block)
    sketch = sketch_m.group(1).strip() if sketch_m else ""
    is_goal = _TAG_GOAL.search(block) is not None
    return label, needs, sketch, is_goal

def split_comment_blocks(body: str) -> tuple[str, dict[str, str], list[str]]:

    parts = _BLOCK_BOUNDARY.split(body)
    prelude = parts[0]
    blocks: dict[str, str] = {}
    order: list[str] = []
    seen = prelude
    for chunk in parts[1:]:
        short = block_lean_name(chunk)
        if short is None:

            prelude = prelude + chunk
            seen += chunk
            continue
        name = _full_name(_namespace_at(seen), short)
        blocks[name] = chunk
        order.append(name)
        seen += chunk
    return prelude, blocks, order

def parse_nodes(body: str) -> list[Node]:

    _, blocks, order = split_comment_blocks(body)
    nodes: list[Node] = []
    for name in order:
        block = blocks[name]
        label, needs, sketch, is_goal = _parse_header(block)
        nodes.append(
            Node(
                label=label or name.rsplit(".", 1)[-1],
                lean_name=name,
                deps=needs,
                sketch=sketch,
                is_goal=is_goal,
                block=block,
            )
        )
    return nodes

def goal_node(nodes: list[Node], *, main_label: str | None = None) -> Node | None:

    if main_label is not None:
        for n in nodes:
            if n.label == main_label or n.lean_name == main_label:
                return n
    flagged = [n for n in nodes if n.is_goal]
    if flagged:
        return flagged[-1]
    return nodes[-1] if nodes else None

def _reassemble(prelude: str, blocks: dict[str, str], order: list[str]) -> str:
    return prelude + "".join(blocks[n] for n in order)

@dataclass
class CommitResult:
    committed: list[str]
    rejected: list[str]
    final_ok: bool

async def commit_comment_bodies(
    canonical: str | Path,
    proved: dict[str, str],
    *,
    project_dir: str | Path | None = None,
    timeout: float = 180.0,
) -> CommitResult:

    canonical = Path(canonical)
    original = canonical.read_text()
    prelude, blocks, order = split_comment_blocks(original)

    candidates = {n: b for n, b in proved.items() if n in blocks}
    if not candidates:
        res = await verify_blueprint(canonical, project_dir=project_dir, timeout=timeout)
        return CommitResult(committed=[], rejected=[], final_ok=res.ok)

    trial = dict(blocks)
    trial.update(candidates)
    canonical.write_text(_reassemble(prelude, trial, order))
    res = await verify_blueprint(canonical, project_dir=project_dir, timeout=timeout)
    if res.ok:
        return CommitResult(committed=list(candidates), rejected=[], final_ok=True)

    canonical.write_text(original)
    committed: list[str] = []
    rejected: list[str] = []
    accepted = dict(blocks)
    for name, new_block in candidates.items():
        probe = dict(accepted)
        probe[name] = new_block
        canonical.write_text(_reassemble(prelude, probe, order))
        res = await verify_blueprint(canonical, project_dir=project_dir, timeout=timeout)
        if res.ok:
            accepted = probe
            committed.append(name)
        else:
            rejected.append(name)
    canonical.write_text(_reassemble(prelude, accepted, order))
    final = await verify_blueprint(canonical, project_dir=project_dir, timeout=timeout)
    return CommitResult(committed=committed, rejected=rejected, final_ok=final.ok)
