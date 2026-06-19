from __future__ import annotations

import asyncio
import logging
import time
import uuid
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

from ..agents.repairer import build_repairer
from .....agent_sdk.agent import Agent
from .....agent_sdk.runner import run_agent
from .....tools.lean import lean_lsp_mcp_toolset, lean4_skill_toolset
from ..loader import load_dataset
from ..logging import HistoryWriter
from .....schema.dataset_record import DatasetRecord
from ....common.lean_diagnostics import (
    Diagnostic,
    Range,
    count_errors,
    verify_file,
)
from ..verirefine import (
    count_errors_in_scope,
    expand_scope,
    header_region,
    localize,
    try_patch_stage1,
)
from .skeleton import generate_skeleton
from .target_file import target_file

log = logging.getLogger(__name__)

@dataclass
class Stage1Config:
    per_item_budget: int = 4
    llm_model: str | None = None
    project_timeout: float = 120.0
    resume: bool = True

@dataclass
class Stage1Result:
    project_dir: Path
    items_processed: int
    items_compiled: int
    repair_attempts: list[int]
    total_verifier_calls: int
    total_oracle_calls: int
    provenance: dict[int, str] = field(default_factory=dict)

    @property
    def scc(self) -> float:

        if self.items_processed == 0:
            return 0.0
        return self.items_compiled / self.items_processed

    @property
    def arr(self) -> float:

        if not self.repair_attempts:
            return 0.0
        return sum(self.repair_attempts) / len(self.repair_attempts)

    @property
    def pb(self) -> bool:

        return self.items_compiled == self.items_processed

_REPAIR_PROMPT = """\
Fix the compilation errors in the Lean file below. Focus ONLY on the errors \
within this scope (lines {scope_start}-{scope_end}). Do NOT edit anything \
outside this range.

## File
{file_content}

## Diagnostics (errors in scope)
{diagnostics}

## Rules
- Make the smallest change that fixes each error.
- Do not refactor correct code.
- Focus on signatures, imports, binder types, and namespace resolution.
- Leave `sorry` placeholders intact — do NOT fill proof bodies.
- If an error is unfixable, leave a `-- TODO:` comment.
"""

def _repair_prompt(
    file_content: str,
    diagnostics: list[Diagnostic],
    scope: Range,
) -> str:
    diag_text = "\n".join(
        f"  line {d.range.start_line}:{d.range.start_col}: {d.severity}: {d.message}"
        for d in diagnostics
    )
    return _REPAIR_PROMPT.format(
        scope_start=scope.start_line,
        scope_end=scope.end_line,
        file_content=file_content,
        diagnostics=diag_text or "(none)",
    )

async def compile_statements(
    items: list[DatasetRecord],
    *,
    project_dir: Path,
    base_directory: Path | None = None,
    config: Stage1Config | None = None,
    on_item_done: Callable[[int], None] | None = None,
    history: HistoryWriter | None = None,
) -> Stage1Result:

    cfg = config or Stage1Config()
    mcp = lean_lsp_mcp_toolset(project_dir)
    shared_toolsets = [mcp, lean4_skill_toolset()]
    verifier_calls = 0
    oracle_calls = 0
    provenance: dict[int, str] = {}
    repair_attempts: list[int] = []
    compiled = 0

    for item in items:
        f = target_file(item, project_dir)
        log.info("Stage1 [%s] → %s", item.label, f)

        if f.exists():
            saved = f.read_text(encoding="utf-8")
        else:
            saved = ""
            f.touch()

        try:
            reply = await generate_skeleton(item, f, model=cfg.llm_model, project_path=project_dir, shared_toolsets=shared_toolsets)
            oracle_calls += 1
            provenance[item.index] = item.label
        except Exception as exc:
            log.error("GenSkeleton failed for [%s]: %s", item.label, exc)

            f.write_text(saved, encoding="utf-8")
            continue

        ok, diags = await verify_file(f, project_dir=project_dir, timeout=cfg.project_timeout)
        verifier_calls += 1

        scope = _initial_scope(f)
        item_repairs = 0

        for t in range(cfg.per_item_budget):
            if count_errors(diags) == 0:
                break

            loc = localize(diags, scope)
            if not loc:
                scope = expand_scope(scope, diags)
                loc = localize(diags, scope)

            if not loc:

                break

            try:

                pre_repair = f.read_text(encoding="utf-8")
                pre_diags = diags

                agent = build_repairer(cfg.llm_model, project_path=project_dir, shared_toolsets=shared_toolsets)
                prompt = _repair_prompt(pre_repair, loc, scope)
                await run_agent(agent, prompt, verbose=False, log_dir=project_dir)
                oracle_calls += 1

                ok, diags = await verify_file(
                    f, project_dir=project_dir, timeout=cfg.project_timeout
                )
                verifier_calls += 1
                item_repairs += 1

                if not _improved_over(pre_diags, diags, scope):
                    f.write_text(pre_repair, encoding="utf-8")
                    diags = pre_diags

            except Exception as exc:
                log.warning("Repair attempt %d failed for [%s]: %s", t, item.label, exc)
                item_repairs += 1

                ok, diags = await verify_file(
                    f, project_dir=project_dir, timeout=cfg.project_timeout
                )
                verifier_calls += 1

        if count_errors(diags) == 0:
            compiled += 1
            repair_attempts.append(item_repairs)
        else:
            log.warning(
                "Stage1 [%s] finished with %d error(s) after %d repairs",
                item.label,
                count_errors(diags),
                item_repairs,
            )

        if on_item_done is not None:
            on_item_done(item.index + 1)

    await mcp.aclose()
    return Stage1Result(
        project_dir=project_dir,
        items_processed=len(items),
        items_compiled=compiled,
        repair_attempts=repair_attempts,
        total_verifier_calls=verifier_calls,
        total_oracle_calls=oracle_calls,
        provenance=provenance,
    )

def _initial_scope(file_path: Path) -> Range:

    if not file_path.exists():
        return Range(0, 0, 0, 0)
    text = file_path.read_text(encoding="utf-8")
    hdr = header_region(text)

    n_lines = len(text.splitlines()) or 1
    return Range(hdr.start_line, hdr.start_col, n_lines, 0)

def _improved_over(
    old_diags: list[Diagnostic],
    new_diags: list[Diagnostic],
    scope: Range,
) -> bool:

    old_err = count_errors(old_diags)
    old_loc = count_errors_in_scope(old_diags, scope)
    new_err = count_errors(new_diags)
    new_loc = count_errors_in_scope(new_diags, scope)
    return (new_err < old_err) or (new_err == old_err and new_loc < old_loc)
