from __future__ import annotations

from pathlib import Path
from typing import Any, Callable

from .....agent_sdk.agent import Agent
from .....agent_sdk.events import Final
from .....agent_sdk.session import Session, ToolContext
from .....tasks import TaskPool
from .prover_brainstormers import (
    BRAINSTORM_LATEX_GUIDED,
    BRAINSTORM_LATEX_TRANSLATE,
    BRAINSTORM_LEAN_NATIVE,
    build_brainstormer,
)
from .rater import build_rater

_BRAINSTORMER_SPECS = (
    ("BrainstormLatexTranslate", "LaTeX-Translate", BRAINSTORM_LATEX_TRANSLATE),
    ("BrainstormLatexGuided",    "LaTeX-Guided",    BRAINSTORM_LATEX_GUIDED),
    ("BrainstormLeanNative",     "Lean-Native",     BRAINSTORM_LEAN_NATIVE),
)

async def _run_once(agent: Agent, prompt: str, trace_id: str | None) -> str:

    session = Session(trace_id=trace_id)
    last = ""
    async for ev in agent.run(prompt, session=session):
        if isinstance(ev, Final):
            last = ev.text
    return last

def _format_for_rater(
    results: list[tuple[str, Any]],
    label_by_name: dict[str, str],
) -> str:

    sections = []
    for agent_name, outcome in results:
        label = label_by_name.get(agent_name, agent_name)
        if isinstance(outcome, BaseException):
            body = f"[brainstormer failed: {outcome.__class__.__name__}: {outcome}]"
        else:
            body = str(outcome).strip() or "[brainstormer returned empty output]"
        sections.append(f"## {label}\n\n{body}")
    return (
        "Three brainstormers proposed Lean tactic skeletons for the same goal. "
        "Pick the best per the criteria in your system prompt.\n\n"
        + "\n\n---\n\n".join(sections)
    )

def make_brainstorm_tool(
    *,
    model: str | None,
    rater_model: str | None,
    project_path: str | Path | None,
    shared_toolsets: list,
) -> Callable:

    brainstormers: list[tuple[Agent, str]] = []
    label_by_name: dict[str, str] = {}
    for name, label, instruction in _BRAINSTORMER_SPECS:
        agent = build_brainstormer(
            name,
            instruction,
            model,
            project_path=project_path,
            shared_toolsets=shared_toolsets,
        )
        brainstormers.append((agent, label))
        label_by_name[name] = label

    rater = build_rater(rater_model, project_path=project_path)

    async def brainstorm_strategies(
        problem: str,
        tool_context: ToolContext,
    ) -> str:

        pool = TaskPool(max_concurrent=3)
        for agent, _label in brainstormers:
            pool.submit(
                _run_once, agent, problem, tool_context.trace_id,
                name=agent.name,
            )
        results = await pool.wait_for_all()

        rater_prompt = _format_for_rater(results, label_by_name)
        rater_session = Session(trace_id=tool_context.trace_id)
        verdict = ""
        async for ev in rater.run(rater_prompt, session=rater_session):
            if isinstance(ev, Final):
                verdict = ev.text
        if not verdict.strip():
            return (
                "Rater returned no verdict. Brainstormer outputs were:\n\n"
                + rater_prompt
            )
        return verdict

    return brainstorm_strategies
