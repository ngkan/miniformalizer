from __future__ import annotations

import asyncio
import sys
from pathlib import Path

from .agents.annotator import build_annotator
from ....agent_sdk.runner import run_agent
from ....tools.lean import lean4_skill_toolset, lean_lsp_mcp_toolset

async def annotate_project(
    project_dir: Path,
    project_name: str,
    *,
    model: str | None = None,
    file_glob: str = "**/*.lean",
    max_iterations: int = 6,
) -> list[Path]:

    module_dir = project_dir / project_name
    if not module_dir.exists():
        raise FileNotFoundError(f"module directory not found: {module_dir}")

    lean_files = sorted(module_dir.glob(file_glob))
    if not lean_files:
        print(f"  [annotate] no .lean files found under {module_dir}", file=sys.stderr)
        return []

    mcp = lean_lsp_mcp_toolset(project_dir)
    shared_toolsets = [mcp, lean4_skill_toolset()]

    annotated: list[Path] = []
    for lean_file in lean_files:
        rel = lean_file.relative_to(project_dir)
        print(f"  [annotate] {rel}", file=sys.stderr)
        agent = build_annotator(
            model,
            project_path=project_dir,
            shared_toolsets=shared_toolsets,
            max_iterations=max_iterations,
        )
        prompt = (
            f"Annotate all declarations in `{rel}` with leanblueprint-style doc "
            "comments that explain the proof strategy in natural language. "
            "Replace the existing LaTeX placeholders with mathematical prose. "
            "Call `file_done` when finished."
        )
        await run_agent(agent, prompt, verbose=True)
        annotated.append(lean_file)

    await mcp.aclose()
    return annotated

async def annotate_file(
    project_dir: Path,
    file_path: Path,
    *,
    model: str | None = None,
    max_iterations: int = 6,
) -> None:

    rel = file_path.relative_to(project_dir)
    print(f"  [annotate] {rel}", file=sys.stderr)

    mcp = lean_lsp_mcp_toolset(project_dir)
    shared_toolsets = [mcp, lean4_skill_toolset()]

    agent = build_annotator(
        model,
        project_path=project_dir,
        shared_toolsets=shared_toolsets,
        max_iterations=max_iterations,
    )
    prompt = (
        f"Annotate all declarations in `{rel}` with leanblueprint-style doc "
        "comments that explain the proof strategy in natural language. "
        "Replace the existing LaTeX placeholders with mathematical prose. "
        "Call `file_done` when finished."
    )
    await run_agent(agent, prompt, verbose=True)
    await mcp.aclose()

def run_annotate_project(
    project_dir: Path,
    project_name: str,
    *,
    model: str | None = None,
    file_glob: str = "**/*.lean",
    max_iterations: int = 6,
) -> list[Path]:
    return asyncio.run(
        annotate_project(
            project_dir,
            project_name,
            model=model,
            file_glob=file_glob,
            max_iterations=max_iterations,
        )
    )

def run_annotate_file(
    project_dir: Path,
    file_path: Path,
    *,
    model: str | None = None,
    max_iterations: int = 6,
) -> None:
    asyncio.run(
        annotate_file(
            project_dir,
            file_path,
            model=model,
            max_iterations=max_iterations,
        )
    )
