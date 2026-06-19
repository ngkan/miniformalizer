from __future__ import annotations

import typing as t
from pathlib import Path
from typing import Any

from .....agent_sdk.agent import Agent, BaseAgent, LoopAgent, _session_from_kwargs
from .....agent_sdk.events import AgentEvent
from .....agent_sdk.agent_registry import get_agent_model
from .....agent_sdk.model_registry import build_llm
from .....agent_sdk.session import Session
from ....common.lean_diagnostics import count_sorry
from ..prompts import PROVER_SUBAGENT_BASIC
from ..sketch_tools import get_search_replace_tool
from ..validator import validate_sketch

class ProverSubagent(LoopAgent):


    def __init__(
        self,
        *,
        name: str,
        worker: BaseAgent,
        sketch_path: str | Path,
        prompt_template: str = PROVER_SUBAGENT_BASIC,
        project_dir: str | Path | None = None,
        max_episodes: int = 10,
        episode_timeout: float | None = None,
        inspiration_sketches: list[str] | None = None,
        pool: t.Any | None = None,
        observer: t.Any | None = None,
        archive: t.Any | None = None,
        archive_dir: str | Path | None = None,
        archive_label: str | None = None,
    ) -> None:
        self.sketch_path = Path(sketch_path)
        self.prompt_template = prompt_template
        self.project_dir = Path(project_dir) if project_dir is not None else None
        self.inspiration_sketches = inspiration_sketches or []
        self._last_rejection = ""

        self._archive = archive
        self._archive_dir = Path(archive_dir) if archive_dir is not None else None
        self._archive_label = archive_label

        self._budget: t.Any | None = None

        self._pool = pool

        self._outer: Session | None = None

        try:
            self._original_text: str | None = self.sketch_path.read_text()
        except (FileNotFoundError, OSError):
            self._original_text = None

        super().__init__(
            name=name,
            worker=worker,
            max_iterations=max_episodes,
            build_prompt=self._build_episode_prompt,
            iteration_gate=self._budget_gate,
            accept_stop=self._on_worker_escalation,
            on_iteration_end=self._after_episode,
            episode_timeout=episode_timeout,
            observer=observer,
        )

    @property
    def max_episodes(self) -> int:
        return self.max_iterations

    async def run(
        self,
        prompt: str = "",
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:

        outer = session or _session_from_kwargs(session_kwargs)
        outer.state.setdefault("sketch_path", str(self.sketch_path))
        if self.project_dir is not None:
            outer.state.setdefault("project_dir", str(self.project_dir))

        if self._pool is not None:
            outer.state.setdefault("_pantograph_pool", self._pool)

        self._budget = outer.state.get("_nexus_budget")

        self._outer = outer

        try:
            async for ev in super().run(prompt, session=outer):
                yield ev
        finally:
            self._outer = None

        if "_nexus_solved" not in outer.state:
            await self._validate_and_record(outer)

    async def _validate_and_record(self, session: Session) -> None:


        episode = session.state.get("_loop_iteration", self.max_iterations)
        session.state["_nexus_episodes_used"] = episode

        if count_sorry(self.sketch_path.read_text()) > 0:
            session.state["_nexus_solved"] = False
            return

        result = await validate_sketch(
            self.sketch_path,
            project_dir=self.project_dir,
            original_text=self._original_text,
            server=session.state.get("_pantograph_server"),
            pool=session.state.get("_pantograph_pool"),
        )
        session.state["_nexus_validation"] = result.as_dict()
        if result.solved:
            session.state["_nexus_solved"] = True
            session.state["_nexus_episodes_used"] = episode
            self._last_rejection = ""
            return

        session.state["_nexus_solved"] = False
        session.state.setdefault("_nexus_rejections", []).append(
            {"episode": episode, "violations": result.violations}
        )
        self._last_rejection = result.summary()

    async def _budget_gate(self, i: int) -> bool:

        budget = self._budget
        if budget is not None and not budget.take():
            return False
        return True

    async def _on_worker_escalation(self, final, session: Session) -> bool:

        await self._validate_and_record(session)
        return not bool(session.state.get("_nexus_solved", False))

    async def _after_episode(self, session: Session, i: int, final) -> bool:

        await self._validate_and_record(session)
        self._archive_episode(session, i)
        solved = bool(session.state.get("_nexus_solved", False))
        if solved and final.is_error:
            final.is_error = False
            final.error_kind = None
            final.escalate = False
            final.text = (
                f"(solved in {session.state.get('_nexus_episodes_used', i)} episodes)"
            )
        return solved

    def _archive_episode(self, session: Session, i: int) -> None:

        if self._archive is None or self._archive_dir is None:
            return
        episode = session.state.get("_nexus_episodes_used", i)
        solved = bool(session.state.get("_nexus_solved", False))
        validation = session.state.get("_nexus_validation")

        compiled = validation.get("compiled") if validation else None
        label = self._archive_label or self.name
        self._archive_dir.mkdir(parents=True, exist_ok=True)
        snap = self._archive_dir / f"{label}_ep{episode:03d}{self.sketch_path.suffix}"
        try:
            snap.write_text(self.sketch_path.read_text())
        except OSError:
            return
        record = self._archive.add(
            snap,
            generation=episode,
            compiled=compiled,
            metadata={
                "attempt": label,
                "episode": episode,
                "n_sorry": validation.get("n_sorry") if validation else None,
                "violations": validation.get("violations") if validation else None,
            },
        )
        if solved:
            self._archive.mark_solved(record.id)

    def _build_episode_prompt(self, original: str, carryover: str, i: int) -> str:

        sketch_text = self.sketch_path.read_text()
        prompt = _episode_prompt(
            self.prompt_template, sketch_text, self.inspiration_sketches
        )
        if self._last_rejection:
            prompt += (
                "\n\n---\n## The sketch did not yet validate\n"
                f"{self._last_rejection}\n\n"
                "Keep going: close the remaining goals with a genuine proof — no "
                "`sorry`/`admit`, no `native_decide`, do not introduce `axiom`s, "
                "and edit only inside the EVOLVE markers."
            )
        return prompt

def _episode_prompt(
    template: str, sketch_text: str, inspiration: list[str] | None = None
) -> str:

    prev = ""
    if inspiration:
        parts = []
        for i, text in enumerate(inspiration, 1):
            parts.append(f"## Inspiration sketch {i}\n\n```lean\n{text}\n```")
        prev = "\n\n".join(parts)

    return template.format(
        code=sketch_text,
        previous_programs=prev,
    )

def build_nexus_prover(
    *,
    sketch_path: str | Path,
    project_dir: str | Path | None = None,
    model: str | None = None,
    max_episodes: int = 10,
    episode_timeout: float | None = None,
    turns_per_episode: int = 30,
    max_tool_calls: int | None = None,
    instruction: str = "",
    inspiration_sketches: list[str] | None = None,
    pool: Any | None = None,
    observer: Any | None = None,
    worker_callbacks: Any | None = None,
    archive: Any | None = None,
    archive_dir: str | Path | None = None,
    archive_label: str | None = None,
    name: str | None = None,
) -> ProverSubagent:

    worker_kwargs: dict[str, Any] = {}
    if observer is not None:
        worker_kwargs["observer"] = observer
    if worker_callbacks is not None:
        worker_kwargs["callbacks"] = worker_callbacks

    tools: list[Any] = [get_search_replace_tool()]
    prompt_template: str = PROVER_SUBAGENT_BASIC

    _name = name or "NexusProver"
    worker = Agent(
        name=f"{_name}:worker",
        instruction=instruction,
        llm=build_llm(model or get_agent_model("nexus.prover")),
        tools=tools,
        max_iterations=turns_per_episode,
        max_tool_calls=max_tool_calls,
        **worker_kwargs,
    )

    loop_kwargs: dict[str, Any] = {}
    if observer is not None:
        loop_kwargs["observer"] = observer

    return ProverSubagent(
        name=_name,
        worker=worker,
        sketch_path=sketch_path,
        prompt_template=prompt_template,
        project_dir=project_dir,
        max_episodes=max_episodes,
        episode_timeout=episode_timeout,
        inspiration_sketches=inspiration_sketches,
        pool=pool,
        archive=archive,
        archive_dir=archive_dir,
        archive_label=archive_label,
        **loop_kwargs,
    )
