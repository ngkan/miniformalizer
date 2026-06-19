from __future__ import annotations

import typing as t
from pathlib import Path

import pytest

from miniformalizer.agent_sdk.agent import BaseAgent, _session_from_kwargs
from miniformalizer.agent_sdk.events import AgentEvent, Final, IterationStart
from miniformalizer.agent_sdk.session import Session
from miniformalizer.autoformalization.common.lean_checker import server_pool as sp
from miniformalizer.autoformalization.harnesses.nexus import (
    PopEvolveConfig,
    solve_sketch_sample,
    solve_sketch_pop_evolve,
)
from miniformalizer.autoformalization.harnesses.nexus.agents.prover import ProverSubagent

_SKETCH_WITH_SORRY = """import Init

-- EVOLVE-BLOCK-START
theorem t : True := by
  -- EVOLVE-BLOCK-START
  sorry
  -- EVOLVE-BLOCK-END
-- EVOLVE-BLOCK-END
"""

_SKETCH_NO_SORRY = """import Init

-- EVOLVE-BLOCK-START
theorem t : True := by
  -- EVOLVE-BLOCK-START
  trivial
  -- EVOLVE-BLOCK-END
-- EVOLVE-BLOCK-END
"""

class StubServer:


    _counter = 0

    def __init__(self) -> None:
        type(self)._counter += 1
        self.id = type(self)._counter

    async def cleanup(self) -> None:
        pass

    async def check_compile_async(self, text: str, read_header: bool = False) -> None:
        raise RuntimeError("StubServer: no real Pantograph — fall back to lake")

    async def load_sorry_async(self, body: str) -> None:
        pass

class StubWorker(BaseAgent):


    def __init__(self, *, write_on_run: str | None = None) -> None:
        super().__init__()
        self.name = "StubWorker"
        self.write_on_run = write_on_run

    async def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:
        sess = session or _session_from_kwargs(session_kwargs)
        if self.write_on_run is not None:
            spath = sess.state.get("sketch_path")
            if spath:
                Path(spath).write_text(self.write_on_run)
        yield IterationStart(author=self.name, iteration=1)
        yield Final(author=self.name, text="episode done")

def _build_stub_prover(
    sketch_path,
    project_dir,
    model=None,
    enable_goedel=False,
    instruction="",
    max_episodes=10,
    turns_per_episode=30,
    max_tool_calls=None,
    observer=None,
    inspiration_sketches=None,
    pool=None,
    goal_cache=None,
    worker_callbacks=None,
    archive=None,
    archive_dir=None,
    archive_label=None,
    name="StubProver",
    **kwargs,
):

    return ProverSubagent(
        name=name,
        worker=StubWorker(write_on_run=_SKETCH_NO_SORRY),
        sketch_path=sketch_path,
        project_dir=project_dir,
        max_episodes=max_episodes,
        observer=observer,
        pool=pool,
        archive=archive,
        archive_dir=archive_dir,
        archive_label=archive_label,
    )

def _patch_build_prover(monkeypatch, target) -> None:

    monkeypatch.setattr(target, "build_nexus_prover", _build_stub_prover)

def _make_sketch(tmp_path: Path) -> Path:
    p = tmp_path / "Sketch.lean"
    p.write_text(_SKETCH_WITH_SORRY)
    return p

@pytest.fixture(autouse=True)
def _reset_stub_counter() -> t.Iterator[None]:
    StubServer._counter = 0
    yield
    StubServer._counter = 0

@pytest.mark.slow
def test_mode_sample_pool_sharing(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:

    sketch = _make_sketch(tmp_path)
    project_dir = tmp_path / "proj"
    project_dir.mkdir()

    async def _create_stub(project_dir, src, **kw):
        return StubServer()

    monkeypatch.setattr(sp, "create_server_for_source", _create_stub)

    from miniformalizer.autoformalization.harnesses.nexus import runner_sample

    monkeypatch.setattr(runner_sample, "build_nexus_prover", _build_stub_prover)

    result = solve_sketch_sample(
        sketch_path=sketch,
        project_dir=project_dir,
        n_provers=2,
        n_lean_servers=1,
        max_episodes=1,
        turns_per_episode=1,
        timeout=30.0,
        archive=False,
    )

    assert result.n_provers == 2
    assert len(result.attempts) == 2

    assert StubServer._counter <= 1, (
        f"expected ≤1 server subprocess (M=1), got {StubServer._counter}"
    )

@pytest.mark.slow
def test_mode_pop_evolve_pool_sharing(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:

    sketch = _make_sketch(tmp_path)
    project_dir = tmp_path / "proj"
    project_dir.mkdir()

    async def _create_stub(project_dir, src, **kw):
        return StubServer()

    monkeypatch.setattr(sp, "create_server_for_source", _create_stub)

    from miniformalizer.autoformalization.harnesses.nexus import runner_pop_evolve

    monkeypatch.setattr(runner_pop_evolve, "build_nexus_prover", _build_stub_prover)

    async def _stub_rate_sketches(sketches, project_dir, *, llm):
        return [sid for sid, _ in sketches]

    monkeypatch.setattr(runner_pop_evolve, "rate_sketches", _stub_rate_sketches)

    cfg = PopEvolveConfig(
        population_size=4,
        max_total_episodes=4,
        max_episodes=1,
        turns_per_episode=1,
        k_workers=2,
        n_raters=1,
        n_servers=1,
        tournament_size=2,
        elo_snapshot_every=0,
    )

    result = solve_sketch_pop_evolve(
        sketch_path=sketch,
        project_dir=project_dir,
        config=cfg,
    )

    assert StubServer._counter <= 1, (
        f"expected ≤1 server subprocess (M=1), got {StubServer._counter}"
    )

    pop = result.population
    assert pop is not None, "population must exist after an evolutionary run"
    assert len(pop) > 0, "population must contain records"
