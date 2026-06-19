from __future__ import annotations

import asyncio
from collections.abc import Callable
from pathlib import Path
from typing import Any

from ...agent_sdk.agent import LoopAgent
from ...agent_sdk.agent_registry import get_agent_model
from ...agent_sdk.observers import Observer, maybe_create_project_mlflow_observer
from ...agent_sdk.runner import run_agent
from ...project_setup import setup_lean_project
from ...tools.lean_search_tools import search_lean_explorer, search_loogle
from ..common.loop_agent import build_loop_agent, done

__all__ = [
    "done",
    "build_ralph",
    "run_ralph_in_dir",
    "RALPH_INSTRUCTION",
]

def _default_observer(
    project_dir: str | Path,
    experiment_name: str | None = None,
) -> Observer | None:
    return maybe_create_project_mlflow_observer(
        project_dir,
        experiment_name=experiment_name or "ralph",
    )

RALPH_INSTRUCTION = """\
## Role
You are an autonomous a Lean 4 formalizer producing
You are   agent working inside a project directory. You have
access to the full filesystem (scoped to the project root), a shell, and
any additional tools the harness gives you. Your job is to understand the
project, make a plan, and execute it end-to-end.

You operate in a LOOP. Each iteration you receive either the initial task
prompt or `continue`. The next iteration sees whatever you wrote to memory.
Plan your work so you make concrete forward progress every iteration.

## Iteration discipline

  1. On the first iteration, explore the project tree. Understand what is
     already there and what needs to be done. Make a plan and stash it in
     memory.
  2. Pick a small chunk of work. Do it end-to-end: write code, validate it
     works (build / test / check), then commit your progress by writing to
     memory.
  3. Subsequent iterations: read memory (already injected above), pick up
     the next chunk, repeat.
  4. When everything is done, run a final validation, confirm everything
     is clean, then call `done`.

## Tools
Use **relative** paths for filesystem tools. The project root is the
working directory; do not try to escape it. Use lean tools for sanity checks,
correctness checks, and theorem searches.
"""

def build_ralph(
    *,
    project_dir: Path,
    model: str | None = None,
    instruction: str | None = None,
    extra_tools: list[Callable] | None = None,
    memory_path: Path | None = None,
    max_inner_iterations: int = 60,
    max_outer_iterations: int = 12,
    observer: Observer | None = None,
    write_allowed_list: list[str] | None = None,
    read_only_bash: bool = False,
    include_bash: bool = True,
    accept_stop: Callable | None = None,
    on_iteration_end: Callable | None = None,
) -> LoopAgent:


    lean_search_tools = [search_lean_explorer, search_loogle]
    memory_path = memory_path or (project_dir / ".miniformalizer" / "memory" / "ralph.md")

    return build_loop_agent(
        project_dir=project_dir,
        model_alias=model or get_agent_model("ralph"),
        instruction=instruction or RALPH_INSTRUCTION,
        extra_tools=[*lean_search_tools, *(extra_tools or [])],
        memory_path=memory_path,
        worker_name="RalphWorker",
        loop_name="Ralph",
        max_inner_iterations=max_inner_iterations,
        max_outer_iterations=max_outer_iterations,
        observer=observer,
        write_allowed_list=write_allowed_list,
        read_only_bash=read_only_bash,
        include_bash=include_bash,
        accept_stop=accept_stop,
        on_iteration_end=on_iteration_end,
    )

async def _run_ralph_agent(
    agent: LoopAgent, project_dir: Path, *, task: str | None, verbose: bool
) -> None:

    prompt = (
        f"Project root: {project_dir}\n\n"
        "Explore the project, understand the current state, plan the "
        "remaining work, and execute it. Save memory at the end of every "
        "iteration. Call `done` when the work is complete."
    )
    if task:
        prompt += f"\n\nTask: {task}"
    try:
        await run_agent(agent, prompt, verbose=verbose)
    finally:
        aclose = getattr(agent, "aclose", None)
        if aclose is not None:
            await aclose()

def run_ralph_in_dir(
    project_dir: str | Path,
    *,
    model: str | None = None,
    instruction: str | None = None,
    extra_tools: list[Callable] | None = None,
    task: str | None = None,
    max_inner_iterations: int = 60,
    max_outer_iterations: int = 12,
    verbose: bool = True,
    observer: Observer | None | Any = "default",
    experiment_name: str | None = None,
) -> Path:

    project_dir = Path(project_dir).resolve()
    if not project_dir.exists():
        raise FileNotFoundError(f"project directory not found: {project_dir}")

    resolved_observer = (
        _default_observer(project_dir, experiment_name)
        if observer == "default"
        else observer
    )

    return asyncio.run(
        _run_ralph_in_dir(
            project_dir,
            model=model,
            instruction=instruction,
            extra_tools=extra_tools,
            task=task,
            max_inner_iterations=max_inner_iterations,
            max_outer_iterations=max_outer_iterations,
            verbose=verbose,
            observer=resolved_observer,
        )
    )

async def _run_ralph_in_dir(
    project_dir: Path,
    *,
    model: str | None = None,
    instruction: str | None = None,
    extra_tools: list[Callable] | None = None,
    task: str | None = None,
    max_inner_iterations: int = 60,
    max_outer_iterations: int = 12,
    verbose: bool = True,
    observer: Observer | None = None,
) -> Path:
    agent = build_ralph(
        project_dir=project_dir,
        model=model,
        instruction=instruction,
        extra_tools=extra_tools,
        max_inner_iterations=max_inner_iterations,
        max_outer_iterations=max_outer_iterations,
        observer=observer,
    )
    await _run_ralph_agent(agent, project_dir, task=task, verbose=verbose)
    return project_dir

async def ralph_run(
    manifest_path: str | Path,
    project_parent: str | Path,
    project_name: str | None = None,
    *,
    model: str | None = None,
    max_inner_iterations: int = 60,
    max_outer_iterations: int = 12,
    verbose: bool = True,
) -> Path:

    manifest_path = Path(manifest_path).resolve()
    if not manifest_path.exists():
        raise FileNotFoundError(f"manifest not found: {manifest_path}")

    project_parent = Path(project_parent).resolve()
    project_name = project_name or "RalphFmt"
    project_dir = project_parent / project_name
    if not project_dir.exists():
        setup_lean_project(project_parent, project_name)

    target_manifest = project_dir / "manifest.json"
    if not target_manifest.exists():
        target_manifest.write_bytes(manifest_path.read_bytes())

    task = (
        "Read manifest.json and formalize every statement in Lean 4. "
        "Build cleanly with `lake build`, prove every non-prior proof-target "
        "statement, and call `done` when finished."
    )
    return await _run_ralph_in_dir(
        project_dir,
        model=model,
        task=task,
        max_inner_iterations=max_inner_iterations,
        max_outer_iterations=max_outer_iterations,
        verbose=verbose,
        observer=_default_observer(project_dir, "ralph"),
    )

def run_ralph(
    manifest_path: str | Path,
    project_parent: str | Path,
    project_name: str | None = None,
    *,
    model: str | None = None,
    max_inner_iterations: int = 60,
    max_outer_iterations: int = 12,
    verbose: bool = True,
) -> Path:

    return asyncio.run(
        ralph_run(
            manifest_path,
            project_parent,
            project_name,
            model=model,
            max_inner_iterations=max_inner_iterations,
            max_outer_iterations=max_outer_iterations,
            verbose=verbose,
        )
    )
