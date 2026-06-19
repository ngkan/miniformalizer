from __future__ import annotations

import asyncio
import typing as t
from pathlib import Path

import miniformalizer.autoformalization.harnesses.nexus.agents.prover as prover_mod
from miniformalizer.autoformalization.harnesses.nexus.agents.prover import ProverSubagent
from miniformalizer.autoformalization.harnesses.nexus.validator import ValidationResult
from miniformalizer.agent_sdk.agent import BaseAgent, _session_from_kwargs
from miniformalizer.agent_sdk.events import AgentEvent, Final, IterationStart
from miniformalizer.agent_sdk.session import Session

SORRY_SKETCH = "-- EVOLVE-BLOCK-START\nsorry\n-- EVOLVE-BLOCK-END\n"

class StubWorker(BaseAgent):


    def __init__(self, *, write_on_run: str | None = None) -> None:
        super().__init__()
        self.name = "StubWorker"
        self.write_on_run = write_on_run
        self.calls: list[dict] = []

    async def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:
        sess = session or _session_from_kwargs(session_kwargs)
        self.calls.append(
            {
                "episode": sess.state.get("_loop_iteration"),
                "sketch_path": sess.state.get("sketch_path"),
                "project_dir": sess.state.get("project_dir"),
                "prompt": prompt,
            }
        )
        if self.write_on_run is not None and sess.state.get("sketch_path"):
            Path(sess.state["sketch_path"]).write_text(self.write_on_run)
        yield IterationStart(author=self.name, iteration=1)
        yield Final(author=self.name, text="episode done")

def _drain(agent: BaseAgent, prompt: str, session: Session) -> list[AgentEvent]:
    async def _collect() -> list[AgentEvent]:
        return [ev async for ev in agent.run(prompt, session=session)]

    return asyncio.run(_collect())

def test_episode_loop_runs_all_episodes_without_early_stop(tmp_path: Path) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)
    worker = StubWorker()

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=3,
    )
    outer = Session()
    _drain(loop, "go", outer)

    assert len(worker.calls) == 3
    assert [c["episode"] for c in worker.calls] == [1, 2, 3]

    assert outer.state.get("_nexus_solved") is False
    assert outer.state.get("_nexus_episodes_used") == 3

def test_harness_validates_sorry_free_sketch(tmp_path: Path, monkeypatch) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)
    worker = StubWorker(write_on_run="-- EVOLVE-BLOCK-START\ntrivial\n-- EVOLVE-BLOCK-END\n")

    seen: dict = {}

    async def fake_validate(path, **kwargs):
        seen["called"] = True
        return ValidationResult(solved=True, compiled=True, n_errors=0, n_sorry=0)

    monkeypatch.setattr(prover_mod, "validate_sketch", fake_validate)

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=1,
    )
    outer = Session()
    _drain(loop, "go", outer)

    assert seen.get("called") is True
    assert outer.state.get("_nexus_solved") is True

def test_sorry_present_skips_the_validator(tmp_path: Path, monkeypatch) -> None:
    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)

    async def boom(path, **kwargs):
        raise AssertionError("validate_sketch should be skipped when sorry present")

    monkeypatch.setattr(prover_mod, "validate_sketch", boom)

    loop = ProverSubagent(
        name="NexusProver", worker=StubWorker(), sketch_path=sketch, max_episodes=1,
    )
    outer = Session()
    _drain(loop, "go", outer)
    assert outer.state.get("_nexus_solved") is False

def test_episode_loop_seeds_per_episode_session_state(tmp_path: Path) -> None:
    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)
    project = tmp_path / "proj"
    worker = StubWorker()

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=project, max_episodes=1,
    )
    _drain(loop, "go", Session())

    call = worker.calls[0]
    assert call["sketch_path"] == str(sketch)
    assert call["project_dir"] == str(project)
    assert call["episode"] == 1

class _FakePool:


    def __init__(self) -> None:
        self.server = object()
        self.acquired = 0
        self.released = 0
        self.held = 0

    async def acquire(self):
        self.acquired += 1
        self.held += 1
        return self.server

    async def release(self, server) -> None:
        assert server is self.server
        self.released += 1
        self.held -= 1

class _PoolSeesWorker(StubWorker):


    def __init__(self, pool: "_FakePool") -> None:
        super().__init__()
        self._pool = pool
        self.saw_pool: list[bool] = []

    async def run(self, prompt, *, session_kwargs=None, session=None):
        sess = session or _session_from_kwargs(session_kwargs)
        self.saw_pool.append(sess.state.get("_pantograph_pool") is self._pool)
        async for ev in super().run(prompt, session=sess):
            yield ev

def test_pool_seeded_into_session_state(tmp_path: Path) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)
    pool = _FakePool()
    worker = _PoolSeesWorker(pool)

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=3, pool=pool,
    )
    _drain(loop, "go", Session())

    assert pool.acquired == 0, "no per-episode acquire (lease per check instead)"
    assert pool.released == 0, "no per-episode release"
    assert worker.saw_pool == [True, True, True], (
        "the shared pool must be in session state while the episode runs"
    )

def test_pool_seeded_even_when_loop_breaks_early(tmp_path: Path, monkeypatch) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)
    worker = StubWorker(write_on_run="-- EVOLVE-BLOCK-START\ntrivial\n-- EVOLVE-BLOCK-END\n")

    async def fake_validate(path, **kwargs):
        return ValidationResult(solved=True, compiled=True, n_errors=0, n_sorry=0)

    monkeypatch.setattr(prover_mod, "validate_sketch", fake_validate)
    pool = _FakePool()

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=5, pool=pool,
    )
    outer = Session()
    _drain(loop, "go", outer)

    assert outer.state.get("_nexus_solved") is True

    assert pool.acquired == 0
    assert pool.released == 0

def test_episode_loop_uses_disk_as_only_state_carrier(tmp_path: Path) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\nepisode 0 content\nsorry\n-- EVOLVE-BLOCK-END\n")

    worker = StubWorker(
        write_on_run="-- EVOLVE-BLOCK-START\nrewritten by episode N\nsorry\n-- EVOLVE-BLOCK-END\n"
    )
    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch, max_episodes=2,
    )
    _drain(loop, "go", Session())

    assert "episode 0 content" in worker.calls[0]["prompt"]
    assert "rewritten by episode N" in worker.calls[1]["prompt"]

def test_validated_solve_stops_the_loop_early(tmp_path: Path, monkeypatch) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)

    worker = StubWorker(write_on_run="-- EVOLVE-BLOCK-START\ntrivial\n-- EVOLVE-BLOCK-END\n")

    async def fake_validate(path, **kwargs):
        return ValidationResult(solved=True, compiled=True, n_errors=0, n_sorry=0)

    monkeypatch.setattr(prover_mod, "validate_sketch", fake_validate)

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=5,
    )
    outer = Session()
    _drain(loop, "go", outer)

    assert outer.state.get("_nexus_solved") is True
    assert outer.state.get("_nexus_episodes_used") == 1
    assert len(worker.calls) == 1, "loop should stop after the solving episode"

class RewriteSequenceWorker(StubWorker):


    def __init__(self, texts: list[str]) -> None:
        super().__init__()
        self._texts = texts

    async def run(self, prompt, *, session_kwargs=None, session=None):
        sess = session or _session_from_kwargs(session_kwargs)
        self.calls.append(
            {
                "episode": sess.state.get("_loop_iteration"),
                "sketch_path": sess.state.get("sketch_path"),
                "project_dir": sess.state.get("project_dir"),
                "prompt": prompt,
            }
        )
        i = len(self.calls) - 1
        if i < len(self._texts) and sess.state.get("sketch_path"):
            Path(sess.state["sketch_path"]).write_text(self._texts[i])
        yield IterationStart(author=self.name, iteration=1)
        yield Final(author=self.name, text="episode done")

def test_invalid_episode_carries_rejection_into_next_episode(
    tmp_path: Path, monkeypatch
) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)

    worker = RewriteSequenceWorker(
        [
            "-- EVOLVE-BLOCK-START\nbad_proof_1\n-- EVOLVE-BLOCK-END\n",
            "-- EVOLVE-BLOCK-START\nbad_proof_2\n-- EVOLVE-BLOCK-END\n",
        ]
    )

    async def reject(path, **kwargs):
        return ValidationResult(
            solved=False, compiled=True, n_errors=0, n_sorry=0,
            introduced_axioms=["sorryAx"],
            violations=["declares forbidden axiom(s): sorryAx"],
        )

    monkeypatch.setattr(prover_mod, "validate_sketch", reject)

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=2,
    )
    outer = Session()
    _drain(loop, "go", outer)

    assert len(worker.calls) == 2, "an invalid episode must not stop the loop"
    assert outer.state.get("_nexus_solved") is False

    ep2_prompt = worker.calls[1]["prompt"]
    assert "did not yet validate" in ep2_prompt
    assert "INVALID" in ep2_prompt or "forbidden axiom" in ep2_prompt

    assert "bad_proof_1" in ep2_prompt

    rejections = outer.state.get("_nexus_rejections")
    assert rejections and len(rejections) == 2

def test_relay_recovers_after_an_invalid_episode(tmp_path: Path, monkeypatch) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)
    worker = RewriteSequenceWorker(
        [
            "-- EVOLVE-BLOCK-START\nbad_first_try\n-- EVOLVE-BLOCK-END\n",
            "-- EVOLVE-BLOCK-START\ngood_proof\n-- EVOLVE-BLOCK-END\n",
        ]
    )

    verdicts = [
        ValidationResult(
            solved=False, compiled=False, n_errors=2, n_sorry=0,
            violations=["2 Lean error(s)"],
        ),
        ValidationResult(solved=True, compiled=True, n_errors=0, n_sorry=0),
    ]

    async def staged(path, **kwargs):
        return verdicts[min(len(worker.calls) - 1, len(verdicts) - 1)]

    monkeypatch.setattr(prover_mod, "validate_sketch", staged)

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=5,
    )
    outer = Session()
    _drain(loop, "go", outer)

    assert outer.state.get("_nexus_solved") is True
    assert outer.state.get("_nexus_episodes_used") == 2
    assert len(worker.calls) == 2, "loop stops on the solving episode, not before"

    assert "did not yet validate" in worker.calls[1]["prompt"]

def test_shared_budget_caps_episodes(tmp_path: Path) -> None:

    sketch = tmp_path / "s.lean"
    sketch.write_text(SORRY_SKETCH)
    worker = StubWorker()

    class _Budget:
        def __init__(self, n: int) -> None:
            self._left = n

        def take(self) -> bool:
            if self._left <= 0:
                return False
            self._left -= 1
            return True

    loop = ProverSubagent(
        name="NexusProver", worker=worker, sketch_path=sketch,
        project_dir=tmp_path / "proj", max_episodes=5,
    )
    outer = Session()
    outer.state["_nexus_budget"] = _Budget(2)
    _drain(loop, "go", outer)

    assert len(worker.calls) == 2, "budget of 2 should cap a 5-episode prover"
