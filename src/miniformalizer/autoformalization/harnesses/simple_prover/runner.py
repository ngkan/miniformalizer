from __future__ import annotations

import asyncio
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from ....agent_sdk.observers import maybe_create_project_mlflow_observer
from ....agent_sdk.runner import run_agent
from ...common.guidance import gather_informal_guidance, informal_guidance_block
from ...common.lean_diagnostics import (
    count_errors,
    count_sorry,
    find_lake_root,
    verify_file,
)
from ...common.lean_integrity import check_lean_integrity
from ...common.runner_transaction import (
    integrity_error as file_integrity_error,
    restore_file,
    snapshot_file,
    verify_compilable,
)
from ....agent_sdk.agent_registry import get_agent_model
from ....tools.bundles import local_lean_toolkit
from ...common.loop_agent import build_loop_agent
from .prompts import SIMPLE_PROVER_SYSTEM, SIMPLE_PROVER_USER

@dataclass
class SimpleResult:
    solved: bool
    target_file: Path
    project_dir: Path
    remaining_sorry: int
    n_errors: int
    integrity_error: str | None = None
    error: str | None = None

@dataclass
class _TargetValidation:
    solved: bool
    remaining_sorry: int
    n_errors: int
    integrity_error: str | None

    def as_state(self) -> dict[str, object]:
        return {
            "solved": self.solved,
            "remaining_sorry": self.remaining_sorry,
            "n_errors": self.n_errors,
            "integrity_error": self.integrity_error,
        }

def _validation_feedback(validation: _TargetValidation) -> str:
    parts = [
        "`done` was rejected by the harness validation.",
        f"Remaining `sorry` count: {validation.remaining_sorry}.",
        f"Lean error count: {validation.n_errors}.",
    ]
    if validation.integrity_error:
        parts.append(f"Statement integrity issue: {validation.integrity_error}.")
    parts.append(
        "Continue proving the target file; do not call `done` again until "
        "`lean_sorry_goals` and the file validation indicate that all goals are closed."
    )
    return "\n".join(parts)

def _resolve_project_and_target(
    project_dir: str | Path, target_file: str | Path
) -> tuple[Path, Path]:

    proj = Path(project_dir).resolve()
    if not proj.exists():
        raise FileNotFoundError(f"project directory not found: {proj}")
    if not ((proj / "lakefile.toml").exists() or (proj / "lakefile.lean").exists()):
        raise FileNotFoundError(f"not a Lake project (no lakefile): {proj}")

    target = Path(target_file)
    target = target if target.is_absolute() else (proj / target)
    target = target.resolve()
    if not target.exists():
        raise FileNotFoundError(f"target file not found: {target}")
    if target.suffix != ".lean":
        raise ValueError(f"target is not a .lean file: {target}")
    try:
        target.relative_to(proj)
    except ValueError as exc:
        raise ValueError(
            f"target file must be inside the project root: {target} not under {proj}"
        ) from exc
    return proj, target

async def _validate_target(
    *,
    target: Path,
    project_dir: Path,
    before_text: str,
) -> _TargetValidation:
    ok, diags = await verify_file(target, project_dir=project_dir)
    n_errors = count_errors(diags)
    after_text = target.read_text()
    remaining = count_sorry(after_text)
    integrity_error = check_lean_integrity(before_text, after_text).error
    return _TargetValidation(
        solved=ok and n_errors == 0 and remaining == 0 and integrity_error is None,
        remaining_sorry=remaining,
        n_errors=n_errors,
        integrity_error=integrity_error,
    )

def _simple_prover_stop_hooks(
    *,
    target: Path,
    project_dir: Path,
    before_text: str,
):
    async def _record_validation(session: Any) -> _TargetValidation:
        validation = await _validate_target(
            target=target,
            project_dir=project_dir,
            before_text=before_text,
        )
        session.state["_simple_prover_last_validation"] = validation.as_state()
        return validation

    async def accept_stop(final: Any, session: Any) -> bool:

        validation = await _record_validation(session)
        if not validation.solved:
            session.state["_simple_prover_stop_rejected"] = validation.as_state()
            session.state["_loop_rejected_stop_feedback"] = _validation_feedback(
                validation
            )
        return validation.solved

    async def on_iteration_end(session: Any, iteration: int, final: Any) -> bool:

        validation = await _record_validation(session)
        return validation.solved

    return accept_stop, on_iteration_end

def _simple_prover_summarize(prev: Any, history: list[Any], iteration: int) -> str:
    return str(getattr(prev, "text", "") or "")

def build_simple_prover(
    *,
    project_dir: Path,
    target: Path,
    target_rel: str,
    model: str | None = None,
    max_inner_iterations: int = 250,
    max_outer_iterations: int = 3,
    observer: object | None = None,
    accept_stop: Any = None,
    on_iteration_end: Any = None,
):

    return build_loop_agent(
        project_dir=project_dir,
        model_alias=model or get_agent_model("simple_prover"),
        instruction=SIMPLE_PROVER_SYSTEM,
        extra_tools=[
            *local_lean_toolkit(project_dir=project_dir, target_file=target),
        ],
        memory_path=None,
        worker_name="SimpleProverWorker",
        loop_name="SimpleProver",
        max_inner_iterations=max_inner_iterations,
        max_outer_iterations=max_outer_iterations,
        observer=observer,
        write_allowed_list=[target_rel],
        include_bash=False,
        accept_stop=accept_stop,
        on_iteration_end=on_iteration_end,
        summarize=_simple_prover_summarize,
    )

async def run_simple_prover_in_dir_async(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    model: str | None = None,
    max_outer_iterations: int = 3,
    max_inner_iterations: int = 250,
    observer: object | None = None,
    verbose: bool = True,
) -> SimpleResult:

    proj, target = _resolve_project_and_target(project_dir, target_file)
    if observer is None:
        observer = maybe_create_project_mlflow_observer(
            proj,
            experiment_name="simple_prover",
        )
    target_rel = str(target.relative_to(proj))
    before_text = target.read_text()
    accept_stop, on_iteration_end = _simple_prover_stop_hooks(
        target=target,
        project_dir=proj,
        before_text=before_text,
    )

    agent = build_simple_prover(
        project_dir=proj,
        target=target,
        target_rel=target_rel,
        model=model,
        max_inner_iterations=max_inner_iterations,
        max_outer_iterations=max_outer_iterations,
        observer=observer,
        accept_stop=accept_stop,
        on_iteration_end=on_iteration_end,
    )
    guidance = informal_guidance_block(gather_informal_guidance(proj))
    prompt = (
        SIMPLE_PROVER_USER.format(project_dir=proj, target_rel=target_rel)
        + guidance
    )
    await run_agent(agent, prompt, verbose=verbose)

    validation = await _validate_target(target=target, project_dir=proj, before_text=before_text)
    return SimpleResult(
        solved=validation.solved,
        target_file=target,
        project_dir=proj,
        remaining_sorry=validation.remaining_sorry,
        n_errors=validation.n_errors,
        integrity_error=validation.integrity_error,
    )

def run_simple_prover_in_dir(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    model: str | None = None,
    max_outer_iterations: int = 3,
    max_inner_iterations: int = 250,
    observer: object | None = None,
    verbose: bool = True,
) -> SimpleResult:

    return asyncio.run(
        run_simple_prover_in_dir_async(
            project_dir,
            target_file=target_file,
            model=model,
            max_outer_iterations=max_outer_iterations,
            max_inner_iterations=max_inner_iterations,
            observer=observer,
            verbose=verbose,
        )
    )

async def run_simple_prover_transactional_in_dir_async(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    model: str | None = None,
    max_outer_iterations: int = 3,
    max_inner_iterations: int = 250,
    max_attempts: int = 3,
    observer: object | None = None,
    verbose: bool = True,
) -> SimpleResult:


    if max_attempts < 1:
        raise ValueError("max_attempts must be >= 1")

    proj, target = _resolve_project_and_target(project_dir, target_file)
    original_text = snapshot_file(target)
    original_verification = await verify_compilable(target, project_dir=proj)
    last_good_text = original_text if original_verification.ok else None
    last_result: SimpleResult | None = None

    for attempt in range(max_attempts):
        result = await run_simple_prover_in_dir_async(
            proj,
            target_file=target,
            model=model,
            max_outer_iterations=max_outer_iterations,
            max_inner_iterations=max_inner_iterations,
            observer=observer,
            verbose=verbose,
        )
        last_result = result
        current_text = snapshot_file(target)
        guard_error = file_integrity_error(original_text, current_text)
        if guard_error is not None:
            restore_file(target, original_text)
            restored = await verify_compilable(target, project_dir=proj)
            return SimpleResult(
                solved=False,
                target_file=target,
                project_dir=proj,
                remaining_sorry=restored.remaining_sorry,
                n_errors=restored.n_errors,
                integrity_error=guard_error,
                error=guard_error,
            )

        verification = await verify_compilable(target, project_dir=proj)
        if verification.ok:
            last_good_text = current_text
            if verification.remaining_sorry == 0 and result.solved:
                return SimpleResult(
                    solved=True,
                    target_file=target,
                    project_dir=proj,
                    remaining_sorry=0,
                    n_errors=0,
                )
            continue

        if last_good_text is not None:
            restore_file(target, last_good_text)
        elif attempt < max_attempts - 1:
            restore_file(target, original_text)

    if last_good_text is not None:
        restore_file(target, last_good_text)
        final = await verify_compilable(target, project_dir=proj)
        final_integrity = file_integrity_error(original_text, snapshot_file(target))
        return SimpleResult(
            solved=final.ok and final.remaining_sorry == 0 and final_integrity is None,
            target_file=target,
            project_dir=proj,
            remaining_sorry=final.remaining_sorry,
            n_errors=final.n_errors,
            integrity_error=final_integrity,
            error=final.error if not final.ok else final_integrity,
        )

    restore_file(target, original_text)
    final = await verify_compilable(target, project_dir=proj)
    err = (
        (last_result.error if last_result is not None else None)
        or final.error
        or "No compilable snapshot available after transactional prover attempts"
    )
    return SimpleResult(
        solved=False,
        target_file=target,
        project_dir=proj,
        remaining_sorry=final.remaining_sorry,
        n_errors=final.n_errors,
        integrity_error=last_result.integrity_error if last_result is not None else None,
        error=err,
    )

def run_simple_prover_transactional_in_dir(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    model: str | None = None,
    max_outer_iterations: int = 3,
    max_inner_iterations: int = 250,
    max_attempts: int = 3,
    observer: object | None = None,
    verbose: bool = True,
) -> SimpleResult:

    return asyncio.run(
        run_simple_prover_transactional_in_dir_async(
            project_dir,
            target_file=target_file,
            model=model,
            max_outer_iterations=max_outer_iterations,
            max_inner_iterations=max_inner_iterations,
            max_attempts=max_attempts,
            observer=observer,
            verbose=verbose,
        )
    )

def run_simple_prover_on_file(
    target_file: str | Path,
    *,
    project_dir: str | Path | None = None,
    model: str | None = None,
    max_outer_iterations: int = 3,
    max_inner_iterations: int = 250,
    observer: object | None = None,
    verbose: bool = True,
) -> SimpleResult:

    root = (
        Path(project_dir).resolve()
        if project_dir is not None
        else find_lake_root(target_file)
    )
    target = Path(target_file)
    if project_dir is None:
        target = target.resolve()
    return run_simple_prover_in_dir(
        root,
        target_file=target,
        model=model,
        max_outer_iterations=max_outer_iterations,
        max_inner_iterations=max_inner_iterations,
        observer=observer,
        verbose=verbose,
    )
