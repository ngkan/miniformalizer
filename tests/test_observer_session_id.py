from __future__ import annotations

import asyncio
import tempfile
from pathlib import Path

import pytest

from miniformalizer.agent_sdk.agent import Agent, LoopAgent, ParallelAgent
from miniformalizer.agent_sdk.session import Session
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse
from miniformalizer.agent_sdk.events import UsageChunk

mlflow = pytest.importorskip("mlflow")

class StubBackend(LLMBackend):


    def __init__(self, model: str = "stub/model-1") -> None:
        self._model = model

    @property
    def model(self) -> str | None:
        return self._model

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        return LLMResponse(
            message={"role": "assistant", "content": "hi"},
            usage=UsageChunk(prompt_tokens=10, completion_tokens=5),
        )

def _mk_observer(tmp: Path):
    from miniformalizer.agent_sdk.observers import MLflowObserver

    mlflow.set_tracking_uri(f"sqlite:///{tmp / 'mlflow.db'}")

    mlflow.set_experiment("sesstest")
    return MLflowObserver(mlflow=mlflow, experiment_name="sesstest")

def _all_session_ids(observer) -> list[str | None]:

    mlflow.flush_trace_async_logging()
    exp_id = observer._experiment_id
    traces = mlflow.search_traces(
        experiment_ids=[exp_id], return_type="list", max_results=100
    )
    return [dict(t.info.trace_metadata).get("mlflow.trace.session") for t in traces]

def test_single_agent_trace_has_session(tmp_path):
    obs = _mk_observer(tmp_path)
    agent = Agent(name="Solo", llm=StubBackend(), instruction="x", tools=[], observer=obs)

    async def go():
        async for _ in agent.run("hello"):
            pass

    asyncio.run(go())
    sids = _all_session_ids(obs)
    assert sids, "no traces recorded"
    assert all(s for s in sids), f"trace missing session: {sids}"

def test_parallel_children_share_one_session(tmp_path):

    obs = _mk_observer(tmp_path)
    children = [
        Agent(name=f"Child{i}", llm=StubBackend(), instruction="x", tools=[], observer=obs)
        for i in range(2)
    ]
    parent = ParallelAgent(name="Parent", agents=children, observer=obs)

    async def go():
        async for _ in parent.run("hello"):
            pass

    asyncio.run(go())
    sids = _all_session_ids(obs)
    assert sids, "no traces recorded"
    assert all(s for s in sids), f"some trace missing session: {sids}"

    assert len(set(sids)) == 1, f"expected one shared session, got {set(sids)}"

def test_concurrent_loop_workers_share_seeded_session(tmp_path):

    obs = _mk_observer(tmp_path)
    shared_session = "nexus-run-abc123"
    workers = [
        LoopAgent(
            name="NexusProver",
            worker=Agent(
                name="Worker", llm=StubBackend(), instruction="x", tools=[], observer=obs
            ),
            max_iterations=1,
            observer=obs,
        )
        for _ in range(2)
    ]

    async def go():

        async def drive(w):
            sess = Session()
            sess.state["session_id"] = shared_session
            async for _ in w.run("hello", session=sess):
                pass

        await asyncio.gather(*(drive(w) for w in workers))

    asyncio.run(go())
    sids = _all_session_ids(obs)
    assert sids, "no traces recorded"
    assert all(s for s in sids), f"some trace missing session: {sids}"
    assert set(sids) == {shared_session}, (
        f"expected one shared session {shared_session!r}, got {set(sids)}"
    )
