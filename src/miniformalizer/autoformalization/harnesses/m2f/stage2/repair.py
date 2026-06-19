from __future__ import annotations

import asyncio
import logging
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

from ..agents.error_fixer import build_error_fixer
from ..agents.proof_planner import build_proof_planner
from ..agents.proof_writer import build_proof_writer

from .....agent_sdk.runner import run_agent
from .....tools.lean import lean_lsp_mcp_toolset, lean4_skill_toolset
from .....schema.dataset_record import DatasetRecord
from ..stage1.target_file import target_file
from ....common.lean_diagnostics import (
    Diagnostic,
    count_errors,
    count_sorry,
    verify_file,
)
from ..verirefine import stage2_improved
from .goal_state import build_goal_prompt, locate_target_hole

try:
    from .....tools.splitter import split_if_large_and_resolve
except ImportError:
    def split_if_large_and_resolve(f: Path, label: str, max_lines: int = 300) -> Path:
        return f

log = logging.getLogger(__name__)

@dataclass
class Stage2Config:
    total_budget: int = 12
    max_plans: int = 3
    max_writes_per_plan: int = 3
    llm_model: str | None = None
    project_timeout: float = 120.0
    split_threshold: int = 300
    resume: bool = True

@dataclass
class Stage2Result:
    project_dir: Path
    items_processed: int
    items_repaired: int
    total_attempts: list[int]
    total_verifier_calls: int
    total_oracle_calls: int

    @property
    def psr(self) -> float:

        if self.items_processed == 0:
            return 0.0
        return self.items_repaired / self.items_processed

    @property
    def average_attempts(self) -> float:
        if not self.total_attempts:
            return 0.0
        return sum(self.total_attempts) / len(self.total_attempts)

def _error_fix_prompt(file_content: str, diagnostic: Diagnostic) -> str:
    return (
        f"Fix the following compilation error in the Lean file below.\n\n"
        f"## Error\n"
        f"  line {diagnostic.range.start_line}:{diagnostic.range.start_col}: "
        f"{diagnostic.severity}: {diagnostic.message}\n\n"
        f"## File\n{file_content}\n\n"
        f"## Rules\n"
        f"- Make the smallest change that fixes this error.\n"
        f"- Do not modify declaration signatures.\n"
        f"- Do not refactor correct code.\n"
    )

def _rel_path(file_path: Path, project_dir: Path) -> str:
    try:
        return str(file_path.resolve().relative_to(project_dir.resolve()))
    except ValueError:
        return str(file_path)

def _plan_prompt(
    item: DatasetRecord,
    file_path: Path,
    project_dir: Path,
    goal_text: str,
    prior_plan: str | None,
) -> str:
    header = (
        f"Produce a proof plan for the following statement.\n\n"
        f"## Statement ({item.label})\n{item.content.strip()}\n"
    )
    if item.proof.strip():
        header += f"\n## Existing proof (informal)\n{item.proof.strip()}\n"
    if prior_plan:
        header += (
            f"\n## Prior plan (failed)\n{prior_plan}\n\n"
            f"The previous plan did not lead to a successful proof. "
            f"Revise your strategy. Consider a different approach.\n"
        )
    header += f"\n## Target file (relative to project root)\n{_rel_path(file_path, project_dir)}\n"
    if goal_text:
        header += goal_text
    return header

def _write_prompt(
    item: DatasetRecord,
    file_path: Path,
    project_dir: Path,
    plan_text: str,
    goal_text: str,
) -> str:
    body = (
        f"Fill the proof body for the following statement using the plan below.\n\n"
        f"## Statement ({item.label})\n{item.content.strip()}\n"
    )
    if item.proof.strip():
        body += f"\n## Existing proof (informal)\n{item.proof.strip()}\n"
    body += (
        f"\n## Proof plan\n{plan_text}\n\n"
        f"## Target file (relative to project root)\n{_rel_path(file_path, project_dir)}\n"
        f"{goal_text}\n"
        f"## Rules\n"
        f"- Do NOT modify the declaration signature — only the proof body.\n"
        f"- Replace `sorry` with your proof.\n"
        f"- Verify the file compiles after your edit.\n"
    )
    return body

def _select_error(diagnostics: list[Diagnostic]) -> Diagnostic | None:

    errors = [d for d in diagnostics if d.severity == "error"]
    return errors[0] if errors else None

def _improved_over_stage2(
    old_diags: list[Diagnostic],
    new_diags: list[Diagnostic],
    old_text: str,
    new_text: str,
) -> bool:

    return stage2_improved(
        count_errors(old_diags),
        count_sorry(old_text),
        count_errors(new_diags),
        count_sorry(new_text),
    )

def _is_clean(diagnostics: list[Diagnostic], text: str) -> bool:
    return count_errors(diagnostics) == 0 and count_sorry(text) == 0

async def repair_proofs(
    items: list[DatasetRecord],
    *,
    project_dir: Path,
    base_directory: Path | None = None,
    config: Stage2Config | None = None,
    on_item_done: Callable[[int], None] | None = None,
) -> Stage2Result:

    cfg = config or Stage2Config()
    mcp = lean_lsp_mcp_toolset(project_dir)
    shared_toolsets = [mcp, lean4_skill_toolset()]
    verifier_calls = 0
    oracle_calls = 0
    total_attempts: list[int] = []
    repaired = 0

    for item in items:
        f = target_file(item, project_dir)
        print("f", f)

        f = split_if_large_and_resolve(f, item.label, cfg.split_threshold)

        saved = f.read_text(encoding="utf-8")

        _, diags = await verify_file(f, project_dir=project_dir, timeout=cfg.project_timeout)
        verifier_calls += 1

        t = 0
        item_success = False

        while t < cfg.total_budget:

            print("diags", diags)
            if count_errors(diags) > 0:
                d = _select_error(diags)
                if d is None:
                    break

                pre_text = f.read_text(encoding="utf-8")
                pre_diags = diags

                try:
                    agent = build_error_fixer(cfg.llm_model, project_path=project_dir, shared_toolsets=shared_toolsets)
                    prompt = _error_fix_prompt(pre_text, d)
                    await run_agent(agent, prompt, verbose=False, log_dir=project_dir)
                    oracle_calls += 1
                except Exception as exc:
                    log.warning("ErrorFixer failed for [%s]: %s", item.label, exc)

                _, diags = await verify_file(
                    f, project_dir=project_dir, timeout=cfg.project_timeout
                )
                verifier_calls += 1
                t += 1

                post_text = f.read_text(encoding="utf-8")
                pre_err, post_err = count_errors(pre_diags), count_errors(diags)
                pre_sorry, post_sorry = count_sorry(pre_text), count_sorry(post_text)
                if not (_improved_over_stage2(pre_diags, diags, pre_text, post_text) or _is_clean(diags, post_text)):
                    f.write_text(pre_text, encoding="utf-8")
                    diags = pre_diags
                    log.info(
                        "ErrorFixer [%s]: no improvement (errors %d→%d, sorrys %d→%d) — REVERTED",
                        item.label, pre_err, post_err, pre_sorry, post_sorry,
                    )
                else:
                    log.info(
                        "ErrorFixer [%s]: improved (errors %d→%d, sorrys %d→%d) — KEPT",
                        item.label, pre_err, post_err, pre_sorry, post_sorry,
                    )
                continue

            hole = locate_target_hole(f, item.label)
            cur_text = f.read_text(encoding="utf-8")
            if hole is None and count_sorry(cur_text) == 0:
                item_success = True
                break

            goal_text = build_goal_prompt(f, item.label)
            plan_text: str | None = None

            for c in range(cfg.max_plans):
                if t >= cfg.total_budget:
                    break

                try:
                    planner = build_proof_planner(cfg.llm_model, project_path=project_dir, shared_toolsets=shared_toolsets)
                    pp = _plan_prompt(item, f, project_dir, goal_text, plan_text)
                    plan_text = await run_agent(planner, pp, verbose=False, log_dir=project_dir)
                    oracle_calls += 1
                except Exception as exc:
                    log.warning("ProofPlanner failed for [%s]: %s", item.label, exc)
                    continue

                for r in range(cfg.max_writes_per_plan):
                    if t >= cfg.total_budget:
                        break

                    pre_text = f.read_text(encoding="utf-8")
                    pre_diags = diags

                    try:
                        writer = build_proof_writer(cfg.llm_model, project_path=project_dir, base_directory=base_directory, shared_toolsets=shared_toolsets)
                        wp = _write_prompt(item, f, project_dir, plan_text, goal_text)
                        await run_agent(writer, wp, verbose=False, log_dir=project_dir)
                        oracle_calls += 1
                    except Exception as exc:
                        log.warning(
                            "ProofWriter failed for [%s] (plan %d, write %d): %s",
                            item.label, c, r, exc,
                        )
                        t += 1
                        continue

                    _, diags = await verify_file(
                        f, project_dir=project_dir, timeout=cfg.project_timeout
                    )
                    verifier_calls += 1
                    t += 1

                    cur_text = f.read_text(encoding="utf-8")
                    pre_err, post_err = count_errors(pre_diags), count_errors(diags)
                    pre_sorry, post_sorry = count_sorry(pre_text), count_sorry(cur_text)

                    if _improved_over_stage2(pre_diags, diags, pre_text, cur_text) or _is_clean(diags, cur_text):
                        log.info(
                            "ProofWriter [%s] plan %d write %d: accepted "
                            "(errors %d→%d, sorrys %d→%d) — KEPT",
                            item.label, c, r,
                            pre_err, post_err, pre_sorry, post_sorry,
                        )
                        if _is_clean(diags, cur_text):
                            item_success = True
                            break
                    else:

                        f.write_text(pre_text, encoding="utf-8")
                        diags = pre_diags
                        log.info(
                            "ProofWriter [%s] plan %d write %d: no improvement "
                            "(errors %d→%d, sorrys %d→%d) — REVERTED",
                            item.label, c, r,
                            pre_err, post_err, pre_sorry, post_sorry,
                        )

                if item_success:
                    break

        cur_text = f.read_text(encoding="utf-8")
        _, diags = await verify_file(f, project_dir=project_dir, timeout=cfg.project_timeout)
        verifier_calls += 1

        if _is_clean(diags, cur_text):
            repaired += 1
            total_attempts.append(t)
        else:

            log.warning(
                "Stage2 finished for [%s] after %d attempts (%d errors, %d holes)",
                item.label, t, count_errors(diags), count_sorry(cur_text),
            )

        if on_item_done is not None:
            on_item_done(item.index + 1)

    await mcp.aclose()
    return Stage2Result(
        project_dir=project_dir,
        items_processed=len(items),
        items_repaired=repaired,
        total_attempts=total_attempts,
        total_verifier_calls=verifier_calls,
        total_oracle_calls=oracle_calls,
    )
