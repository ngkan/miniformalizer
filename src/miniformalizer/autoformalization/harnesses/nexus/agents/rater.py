from __future__ import annotations

import re
from pathlib import Path

from .....agent_sdk.agent_registry import get_agent_model
from .....agent_sdk.llm import LLMBackend
from .....agent_sdk.model_registry import build_llm
from ....common.lean_diagnostics import count_errors, count_sorry, verify_file
from ..prompts import RATER

_DECISION_RE = re.compile(r"<decision>\s*(.*?)\s*</decision>", re.DOTALL)

def build_nexus_rater(*, model: str | None = None) -> LLMBackend:

    return build_llm(model or get_agent_model("nexus.rater"))

async def rate_sketches(
    sketches: list[tuple[str, Path]],
    project_dir: Path | None,
    *,
    llm: LLMBackend,
) -> list[str] | None:

    blocks: list[str] = []
    for i, (sid, path) in enumerate(sketches, start=1):
        block = await _format_player_block(i, path, project_dir)
        blocks.append(block)

    prompt = RATER.format(player_blocks="\n\n".join(blocks))
    response = await llm.complete(messages=[{"role": "user", "content": prompt}])
    text = response.message.get("content", "")
    return _parse_decision(text, [sid for sid, _ in sketches])

async def _format_player_block(index: int, path: Path, project_dir: Path | None) -> str:

    try:
        text = path.read_text()
    except (FileNotFoundError, OSError):
        return f"[{index}] {path.name}: FILE NOT FOUND"

    sorry_n = count_sorry(text)
    ok, diags = await verify_file(path, project_dir=project_dir)
    err_n = count_errors(diags)

    lines = [f"[{index}] {path.name}:  errors={err_n}  sorry={sorry_n}"]
    if not ok:
        for d in diags[:5]:
            if d.severity != "error":
                continue
            lines.append(
                f"       L{d.range.start_line + 1}:{d.range.start_col}  {d.message}"
            )
    lines.append("")

    lines.append(text[:6000])
    return "\n".join(lines)

def _parse_decision(text: str, candidate_ids: list[str]) -> list[str] | None:

    m = _DECISION_RE.search(text)
    if not m:
        return None
    inner = m.group(1).strip()

    parts = re.split(r"\s*>\s*", inner)
    ranked: list[list[int]] = []
    for part in parts:
        try:
            eq_indices = [int(x.strip()) for x in re.split(r"\s*=\s*", part) if x.strip()]
        except ValueError:
            return None
        if not eq_indices:
            return None
        ranked.append(eq_indices)

    result: list[str] = []
    for group in ranked:
        for idx in group:
            if 1 <= idx <= len(candidate_ids):
                result.append(candidate_ids[idx - 1])

    if set(result) != set(candidate_ids):
        return None
    return result
