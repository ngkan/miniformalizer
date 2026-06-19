from __future__ import annotations

import asyncio
from pathlib import Path

from ..agents.skeleton_generator import build_skeleton_generator
from .....agent_sdk.agent import Agent
from .....agent_sdk.runner import run_agent
from .....schema.dataset_record import DatasetRecord

_SKELETON_PROMPT = """\
Formalize the following mathematical statement as a Lean 4 declaration skeleton.

## Source context
- Chapter: {chapter} ({chapter_number})
- Section: {section} ({section_number})

## Statement
{content}

## Target file
{target_path}

Search Mathlib for relevant definitions, then write the declaration to the \
target file. The file already exists with prior declarations; append after \
the existing content. Write a `/-- ... -/` docstring above your declaration.

Use `sorry` as the proof body:
- `:= sorry` for `def`
- `:= by sorry` for `theorem`/`lemma`/`instance`
Do NOT use `axiom`.
"""

def _build_prompt(item: DatasetRecord, target_path: Path, project_path: Path | None = None) -> str:
    ctx = item.context
    if project_path is not None:
        try:
            display_path = target_path.resolve().relative_to(project_path.resolve())
        except ValueError:
            display_path = target_path
    else:
        display_path = target_path
    return _SKELETON_PROMPT.format(
        chapter=ctx.chapter or "(none)",
        chapter_number=ctx.chapter_number or "?",
        section=ctx.section or "(none)",
        section_number=ctx.section_number or "?",
        content=item.content.strip(),
        target_path=display_path,
    )

def _build_agent(model: str | None = None, project_path: Path | None = None, shared_toolsets: list | None = None) -> Agent:
    return build_skeleton_generator(model, project_path=project_path, shared_toolsets=shared_toolsets)

async def generate_skeleton(
    item: DatasetRecord,
    target_path: Path,
    *,
    model: str | None = None,
    project_path: Path | None = None,
    shared_toolsets: list | None = None,
) -> str:

    agent = _build_agent(model, project_path, shared_toolsets)
    prompt = _build_prompt(item, target_path, project_path)
    return await run_agent(agent, prompt, verbose=True, log_dir=project_path)
