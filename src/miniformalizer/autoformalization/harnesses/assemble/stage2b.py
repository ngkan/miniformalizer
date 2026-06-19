from __future__ import annotations

import asyncio
import shutil
import sys
import typing as t
from datetime import datetime
from pathlib import Path

from .agents.prover import build_prover, proof_done
from .agents.reviewer import build_reviewer
from ....agent_sdk.agent import Agent, BaseAgent, LoopAgent
from ....agent_sdk.events import AgentEvent, LlmChunk
from ....agent_sdk.runner import run_agent
from ....agent_sdk.session import Session
from ....schema import LatexManifest, StageState

def _snapshot_targets(project_dir: Path, project_name: str) -> list[Path]:

    return [
        project_dir / project_name,
        project_dir / f"{project_name}.lean",
    ]

def _snapshot_project(project_dir: Path, project_name: str, dest: Path) -> None:

    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    for src in _snapshot_targets(project_dir, project_name):
        if not src.exists():
            continue
        target = dest / src.name
        if src.is_dir():
            shutil.copytree(src, target)
        else:
            shutil.copy2(src, target)

def _restore_project(snapshot: Path, project_dir: Path, project_name: str) -> None:

    for cur in _snapshot_targets(project_dir, project_name):
        if cur.is_dir():
            shutil.rmtree(cur)
        elif cur.exists():
            cur.unlink()
    for child in snapshot.iterdir():
        target = project_dir / child.name
        if child.is_dir():
            shutil.copytree(child, target)
        else:
            shutil.copy2(child, target)

class _IterationWrapper(BaseAgent):


    def __init__(
        self,
        *,
        name: str,
        prover: BaseAgent,
        reviewer: BaseAgent,
        project_dir: Path,
        project_name: str,
        brief_builder: t.Callable[[], str],
    ) -> None:
        super().__init__()
        self.name = name
        self.prover = prover
        self.reviewer = reviewer
        self.project_dir = project_dir
        self.project_name = project_name
        self.brief_builder = brief_builder
        self._iter = 0

    def _setup_iteration(self) -> Path:

        self._iter += 1
        meta_dir = self.project_dir / ".miniformalizer"
        meta_dir.mkdir(parents=True, exist_ok=True)

        scratch = meta_dir / "current_change.md"
        scratch.write_text(
            "# Current iteration change log\n\n"
            "Reset at the start of each Stage 2b iteration. Prover "
            "and Reviewer append here as they work.\n\n",
            encoding="utf-8",
        )
        issues_path = meta_dir / "issue.md"
        if not issues_path.exists():
            issues_path.write_text(
                "# Stage 2b issue tracker\n\n"
                "Cumulative across iterations. Each entry has a status header "
                "(`[open]` / `[closed: reason]`).\n\n",
                encoding="utf-8",
            )

        snap_dir = meta_dir / "snapshots" / f"iter_{self._iter:03d}"
        _snapshot_project(self.project_dir, self.project_name, snap_dir)
        print(
            f"  [2b] iter {self._iter}: snapshot → {snap_dir.relative_to(self.project_dir)}",
            file=sys.stderr,
        )
        return snap_dir

    def _make_session(self, snap_dir: Path) -> Session:

        s = Session()
        s.state["_snapshot_dir"] = str(snap_dir)
        s.state["_project_dir"] = str(self.project_dir)
        s.state["_project_name"] = self.project_name
        s.state["_iteration"] = self._iter
        return s

    async def run(
        self,
        prompt: str,
        *,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:
        snap_dir = self._setup_iteration()

        prover_session = self._make_session(snap_dir)
        async for ev in self.prover.run(self.brief_builder(), session=prover_session):
            yield ev

        reviewer_session = self._make_session(snap_dir)
        async for ev in self.reviewer.run(self.brief_builder(), session=reviewer_session):
            yield ev

        if session is not None and reviewer_session.state.get("_escalate"):
            session.state["_escalate"] = True

    async def stream(
        self,
        prompt: str,
        *,
        session: Session | None = None,
    ) -> t.AsyncIterator[LlmChunk | AgentEvent]:
        snap_dir = self._setup_iteration()

        prover_session = self._make_session(snap_dir)
        prover_stream = getattr(self.prover, "stream", None)
        async for ev in (prover_stream or self.prover.run)(
            self.brief_builder(), session=prover_session
        ):
            yield ev

        reviewer_session = self._make_session(snap_dir)
        reviewer_stream = getattr(self.reviewer, "stream", None)
        async for ev in (reviewer_stream or self.reviewer.run)(
            self.brief_builder(), session=reviewer_session
        ):
            yield ev

        if session is not None and reviewer_session.state.get("_escalate"):
            session.state["_escalate"] = True

    async def aclose(self) -> None:
        for agent in (self.prover, self.reviewer):
            aclose = getattr(agent, "aclose", None)
            if aclose is not None:
                await aclose()

def _format_proof_targets(
    by_label: dict,
    state: StageState,
) -> str:

    targets: list[str] = []
    for it in state.items:
        if it.status in ("complete", "sorry_ok", "blocked"):
            continue
        stmt = by_label.get(it.label)
        if stmt is None or stmt.role not in ("novel", "preliminary"):
            continue
        deps = ", ".join(d.name for d in stmt.dependencies) if stmt.dependencies else "none"
        proof_block = (
            f"### LaTeX proof\n```latex\n{stmt.proof.strip()}\n```\n"
            if stmt.proof.strip()
            else "### LaTeX proof\n*(none extracted)*\n"
        )
        targets.append(
            f"### `{it.lean_name}` ({stmt.role})  →  `{it.file}`\n"
            f"**Status:** {it.status}  |  **deps:** {deps}\n\n"
            f"#### LaTeX statement\n```latex\n{stmt.content.strip()}\n```\n\n"
            f"{proof_block}"
        )
    if not targets:
        return "*(no novel/preliminary targets remaining)*\n"
    return "\n---\n\n".join(targets)

def _format_brief(
    project_name: str,
    project_dir: Path,
    manifest: LatexManifest,
    state: StageState,
) -> str:

    by_label = {s.name: s for s in manifest.statements}
    rows: list[str] = []
    for it in state.items:
        stmt = by_label.get(it.label)
        role = (stmt.role if stmt else None) or "?"
        rows.append(
            f"- {it.lean_name:<32}  role={role:<11}  status={it.status:<10}  file={it.file}"
        )

    issues_path = project_dir / ".miniformalizer" / "issue.md"
    issues_blob = (
        issues_path.read_text(encoding="utf-8")
        if issues_path.exists()
        else "(no issue.md yet)"
    )

    change_path = project_dir / ".miniformalizer" / "current_change.md"
    change_blob = (
        change_path.read_text(encoding="utf-8")
        if change_path.exists()
        else "(no current_change.md yet)"
    )

    proof_targets = _format_proof_targets(by_label, state)

    return (
        f"# Stage 2b iteration briefing\n\n"
        f"Project: {project_name}\n\n"
        f"## Per-statement state ({len(state.items)} items)\n"
        f"```\n" + "\n".join(rows) + "\n```\n\n"
        f"## Proof targets — LaTeX context\n\n"
        f"Full statement and proof text for every novel/preliminary decl that "
        f"still needs a proof. Use this as your primary informal reference.\n\n"
        f"{proof_targets}\n\n"
        f"## Cumulative issue.md\n"
        f"```\n{issues_blob}\n```\n\n"
        f"## current_change.md (reset just now)\n"
        f"```\n{change_blob}\n```\n\n"
        "Prover: run first. Reviewer: run after Prover; "
        "call `phase_done(...)` if and only if the project is fully green.\n"
    )

def build_stage2b_loop(
    *,
    project_dir: Path,
    project_name: str,
    manifest: LatexManifest,
    state: StageState,
    model: str | None = None,
    max_iterations: int = 6,
) -> LoopAgent:

    prover = build_prover(model, project_dir)
    reviewer = build_reviewer(
        model=model, project_path=project_dir,
    )
    wrapper = _IterationWrapper(
        name="Stage2bIteration",
        prover=prover,
        reviewer=reviewer,
        project_dir=project_dir,
        project_name=project_name,
        brief_builder=lambda: _format_brief(project_name, project_dir, manifest, state),
    )
    return LoopAgent(
        name="Stage2bLoop", worker=wrapper, max_iterations=max_iterations
    )

async def stage2b_run(
    *,
    project_dir: Path,
    project_name: str,
    manifest: LatexManifest,
    state: StageState,
    model: str | None = None,
    max_iterations: int = 6,
) -> None:

    loop = build_stage2b_loop(
        project_dir=project_dir,
        project_name=project_name,
        manifest=manifest,
        state=state,
        model=model,
        max_iterations=max_iterations,
    )
    await run_agent(loop, "", verbose=True)
