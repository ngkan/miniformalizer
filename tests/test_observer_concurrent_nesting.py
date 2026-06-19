from __future__ import annotations

import asyncio
import tempfile
from pathlib import Path

import pytest

from miniformalizer.agent_sdk.agent import Agent, LoopAgent
from miniformalizer.agent_sdk.session import Session
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse
from miniformalizer.agent_sdk.events import (
    Final,
    IterationStart,
    StopChunk,
    TextDeltaChunk,
    ToolCall,
    ToolCallDeltaChunk,
    ToolResult,
    UsageChunk,
)

mlflow = pytest.importorskip("mlflow")

class StubBackend(LLMBackend):


    def __init__(self, *, hang: bool, model: str = "stub/model-1") -> None:
        self._model = model
        self._hang = hang
        self._turn = 0

    @property
    def model(self) -> str | None:
        return self._model

    async def stream(self, messages, tools=None, **kwargs):
        self._turn += 1
        if self._turn == 1:
            yield ToolCallDeltaChunk(
                index=0, call_id="call_1", name="probe", arguments='{"x": "hi"}'
            )
            yield UsageChunk(prompt_tokens=10, completion_tokens=5)
            yield StopChunk(reason="tool_calls")
            return
        if self._hang:
            await asyncio.Event().wait()
            return
        yield TextDeltaChunk(text="done")
        yield UsageChunk(prompt_tokens=8, completion_tokens=3)
        yield StopChunk(reason="stop")

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        return LLMResponse(
            message={"role": "assistant", "content": "x"},
            usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
        )

def _probe(x: str) -> str:

    return "ok"

def _mk_observer(tmp: Path):
    from miniformalizer.agent_sdk.observers import MLflowObserver

    mlflow.set_tracking_uri(f"sqlite:///{tmp / 'mlflow.db'}")
    mlflow.set_experiment("concnest")
    return MLflowObserver(mlflow=mlflow, experiment_name="concnest")

def _make_prover(name: str, *, hang: bool, observer) -> LoopAgent:
    worker = Agent(
        name=f"{name}-Worker",
        llm=StubBackend(hang=hang),
        instruction="x",
        tools=[_probe],
        max_iterations=3,
        observer=observer,
    )
    return LoopAgent(
        name=name, worker=worker, max_iterations=1, episode_timeout=0.5,
        observer=observer,
    )

def test_timed_out_prover_keeps_complete_trace(tmp_path):
    obs = _mk_observer(tmp_path)
    provers = [
        _make_prover("ProverClean1", hang=False, observer=obs),
        _make_prover("ProverHang", hang=True, observer=obs),
        _make_prover("ProverClean2", hang=False, observer=obs),
    ]

    async def go():
        async def drive(p):
            sess = Session()
            sess.state["session_id"] = "concnest-session"
            sess.state["_mlflow_new_trace"] = True
            async for _ in p.run("hello", session=sess):
                pass

        await asyncio.gather(*(drive(p) for p in provers))

    asyncio.run(go())

    mlflow.flush_trace_async_logging()
    traces = mlflow.search_traces(
        experiment_ids=[obs._experiment_id], return_type="list", max_results=500
    )

    roots = {
        s.name
        for t in traces
        for s in t.data.spans
        if not s.parent_id
    }
    assert roots == {
        "agent.run/ProverClean1",
        "agent.run/ProverHang",
        "agent.run/ProverClean2",
    }, f"missing/extra root traces: {roots}"

    for t in traces:
        spans = t.data.spans
        ids = {s.span_id for s in spans}
        names = {s.name for s in spans}

        for s in spans:
            if s.name.startswith("tool/"):
                assert s.parent_id, f"tool span is a trace root: {s.name}"

            if s.parent_id:
                assert s.parent_id in ids, (
                    f"dangling cross-trace parent in {t.info.trace_id}: {s.name}"
                )

        assert "tool/probe" in names, f"trace missing tool span: {names}"

def test_cross_task_context_keeps_nesting(tmp_path):

    obs = _mk_observer(tmp_path)
    from mlflow.tracing.provider import with_active_span
    import contextlib

    sess = Session()
    sess.state["session_id"] = "crosstask-session"
    sess.state["_mlflow_new_trace"] = True

    async def go():

        await obs.on_event(IterationStart(author="W", iteration=1), sess)

        async def task_b():
            parent = sess.state.get("_mlflow_active_span")
            assert parent is not None, "observer should have published the active span"

            scope = with_active_span(parent) if parent is not None else contextlib.nullcontext()
            with scope:
                child_cm = mlflow.start_span("AsyncCompletions")
                child_span = child_cm.__enter__()
            child_cm.__exit__(None, None, None)

            await obs.on_event(
                ToolCall(author="W", name="search", call_id="c1", arguments='{"q":"x"}'),
                sess,
            )
            await obs.on_event(
                ToolResult(author="W", call_id="c1", name="search", response="found"),
                sess,
            )

            return child_span

        child_span = await asyncio.create_task(task_b())

        await obs.on_event(Final(author="W", text="done", is_error=False), sess)

        assert sess.state.get("_mlflow_active_span") is None

        return child_span

    child_span = asyncio.run(go())

    mlflow.flush_trace_async_logging()
    traces = mlflow.search_traces(
        experiment_ids=[obs._experiment_id], return_type="list", max_results=500
    )

    assert len(traces) == 1, f"expected 1 trace, got {len(traces)}"
    spans = traces[0].data.spans
    ids = {s.span_id for s in spans}

    roots = [s for s in spans if not s.parent_id]
    assert len(roots) == 1, f"expected 1 root, got {len(roots)}: {[s.name for s in roots]}"
    assert roots[0].name == "agent.run/W", f"unexpected root name: {roots[0].name}"

    assert child_span.parent_id is not None, "child span should have a parent"
    assert child_span.parent_id in ids, (
        f"child parent {child_span.parent_id} not in trace spans"
    )

    tool_spans = [s for s in spans if s.name == "tool/search"]
    assert len(tool_spans) == 1, f"expected 1 tool/search span, got {len(tool_spans)}"
    assert tool_spans[0].parent_id is not None, "tool/search should have a parent"
    assert tool_spans[0].parent_id in ids, (
        f"tool/search parent {tool_spans[0].parent_id} not in trace spans"
    )

class _CountingBackend(LLMBackend):


    def __init__(self, model: str = "stub/model-1") -> None:
        self._model = model

    @property
    def model(self) -> str | None:
        return self._model

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        return LLMResponse(
            message={"role": "assistant", "content": "done"},
            usage=UsageChunk(
                prompt_tokens=10, completion_tokens=5, reasoning_tokens=2
            ),
        )

def _trace_token_usage(trace) -> dict:

    import json

    raw = dict(trace.info.trace_metadata).get("mlflow.trace.tokenUsage")
    return json.loads(raw) if raw else {}

def test_loop_agent_root_trace_carries_rolled_up_tokens(tmp_path):

    obs = _mk_observer(tmp_path)

    EPISODES = 3
    worker = Agent(
        name="NexusProver:worker",
        llm=_CountingBackend(),
        instruction="x",
        tools=[],
        max_iterations=1,
        observer=obs,
    )
    loop = LoopAgent(
        name="NexusProver", worker=worker, max_iterations=EPISODES, observer=obs
    )

    async def go():
        sess = Session()
        sess.state["session_id"] = "rollup-session"
        async for _ in loop.run("prove", session=sess):
            pass

    asyncio.run(go())

    mlflow.flush_trace_async_logging()
    traces = mlflow.search_traces(
        experiment_ids=[obs._experiment_id], return_type="list", max_results=500
    )

    roots = [s for t in traces for s in t.data.spans if not s.parent_id]
    assert len(roots) == 1, (
        f"expected 1 root trace, got {[s.name for s in roots]}"
    )
    assert roots[0].name == "agent.run/NexusProver"

    loop_trace = next(
        t
        for t in traces
        if any(
            s.name == "agent.run/NexusProver" and not s.parent_id
            for s in t.data.spans
        )
    )
    usage = _trace_token_usage(loop_trace)
    assert usage.get("input_tokens") == EPISODES * 10, usage
    assert usage.get("output_tokens") == EPISODES * 5, usage
    assert usage.get("total_tokens") == EPISODES * 15, usage

    root = roots[0]
    assert root.attributes.get("llm.total_tokens") == EPISODES * 15
    assert root.attributes.get("llm.prompt_tokens.total") == EPISODES * 10

def test_concurrent_loop_provers_roll_up_to_their_own_root(tmp_path):

    obs = _mk_observer(tmp_path)

    K, EPISODES = 3, 2

    def _mk(idx: int) -> LoopAgent:
        worker = Agent(
            name=f"Prover{idx}:worker",
            llm=_CountingBackend(),
            instruction="x",
            tools=[],
            max_iterations=1,
            observer=obs,
        )
        return LoopAgent(
            name=f"Prover{idx}", worker=worker, max_iterations=EPISODES, observer=obs
        )

    async def go():
        async def drive(loop: LoopAgent) -> None:
            sess = Session()
            sess.state["session_id"] = "concurrent-rollup-session"
            async for _ in loop.run("prove", session=sess):
                pass

        await asyncio.gather(*(drive(_mk(i)) for i in range(K)))

    asyncio.run(go())

    mlflow.flush_trace_async_logging()
    traces = mlflow.search_traces(
        experiment_ids=[obs._experiment_id], return_type="list", max_results=500
    )

    by_root: dict[str, dict] = {}
    for t in traces:
        root = next((s for s in t.data.spans if not s.parent_id), None)
        if root is not None and root.name.startswith("agent.run/Prover"):
            by_root[root.name] = _trace_token_usage(t)

    assert set(by_root) == {f"agent.run/Prover{i}" for i in range(K)}, by_root
    for name, usage in by_root.items():
        assert usage.get("total_tokens") == EPISODES * 15, (name, usage)

class _LoopingBackend(LLMBackend):


    def __init__(self, turns: int, model: str = "stub/model-1") -> None:
        self._model = model
        self._turns = turns
        self._n = 0

    @property
    def model(self) -> str | None:
        return self._model

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        self._n += 1
        usage = UsageChunk(prompt_tokens=10, completion_tokens=5)
        if self._n < self._turns:
            return LLMResponse(
                message={
                    "role": "assistant",
                    "content": "",
                    "tool_calls": [
                        {
                            "id": f"c{self._n}",
                            "type": "function",
                            "function": {"name": "_probe", "arguments": '{"x": "go"}'},
                        }
                    ],
                },
                usage=usage,
            )
        return LLMResponse(
            message={"role": "assistant", "content": "done"}, usage=usage
        )

def test_each_completed_turn_is_flushed_mid_run(tmp_path):

    obs = _mk_observer(tmp_path)

    TURNS = 4
    worker = Agent(
        name="W",
        llm=_LoopingBackend(turns=TURNS),
        instruction="x",
        tools=[_probe],
        max_iterations=TURNS + 1,
        observer=obs,
    )

    seen_iteration_spans_mid_run: list[int] = []

    def _ended_iteration_spans_in_store() -> int:

        traces = mlflow.search_traces(
            experiment_ids=[obs._experiment_id], return_type="list", max_results=50
        )
        return sum(
            1
            for t in traces
            for s in t.data.spans
            if s.name.startswith("agent.iteration/W/") and s.end_time_ns
        )

    async def go():
        sess = Session()
        sess.state["session_id"] = "perturn-session"
        async for ev in worker.run("prove", session=sess):

            if isinstance(ev, IterationStart) and ev.iteration == TURNS:
                seen_iteration_spans_mid_run.append(_ended_iteration_spans_in_store())

    asyncio.run(go())

    assert seen_iteration_spans_mid_run, "final-turn IterationStart never observed"

    assert seen_iteration_spans_mid_run[0] >= TURNS - 2, (
        f"expected >= {TURNS - 2} completed turns flushed mid-run, "
        f"saw {seen_iteration_spans_mid_run[0]}"
    )

def test_live_trace_token_usage_is_not_double_counted(tmp_path):

    obs = _mk_observer(tmp_path)

    TURNS = 4
    worker = Agent(
        name="W",
        llm=_LoopingBackend(turns=TURNS),
        instruction="x",
        tools=[_probe],
        max_iterations=TURNS + 1,
        observer=obs,
    )

    live_usages: list[dict] = []

    async def go():
        sess = Session()
        sess.state["session_id"] = "live-usage-session"
        async for ev in worker.run("prove", session=sess):
            if isinstance(ev, IterationStart) and ev.iteration == TURNS:
                traces = mlflow.search_traces(
                    experiment_ids=[obs._experiment_id],
                    return_type="list",
                    max_results=50,
                )
                live_usages.extend(_trace_token_usage(t) for t in traces)

    asyncio.run(go())

    totals = [u.get("total_tokens", 0) for u in live_usages if u]
    assert totals, "expected a live trace token rollup"

    assert max(totals) <= (TURNS - 1) * 15, totals

def test_loop_agent_worker_nests_under_iteration_span(tmp_path):

    obs = _mk_observer(tmp_path)

    EPISODES = 2
    worker = Agent(
        name="NexusProver:worker",
        llm=_CountingBackend(),
        instruction="x",
        tools=[],
        max_iterations=1,
        observer=obs,
    )
    loop = LoopAgent(
        name="NexusProver", worker=worker, max_iterations=EPISODES, observer=obs
    )

    async def go():
        sess = Session()
        sess.state["session_id"] = "nesting-session"
        async for _ in loop.run("prove", session=sess):
            pass

    asyncio.run(go())

    mlflow.flush_trace_async_logging()
    traces = mlflow.search_traces(
        experiment_ids=[obs._experiment_id], return_type="list", max_results=500
    )

    assert len(traces) == 1, f"expected 1 trace, got {len(traces)}"
    spans = traces[0].data.spans
    ids = {s.span_id for s in spans}

    roots = [s for s in spans if not s.parent_id]
    assert len(roots) == 1, f"expected 1 root span, got {len(roots)}"
    assert roots[0].name == "agent.run/NexusProver"

    worker_spans = [s for s in spans if s.name.startswith("agent.run/NexusProver:worker/ep")]
    assert len(worker_spans) == EPISODES, (
        f"expected {EPISODES} worker runs, got {len(worker_spans)}"
    )

    iteration_spans = {
        s.span_id: s
        for s in spans
        if s.name.startswith("agent.iteration/NexusProver/")
    }

    for w in worker_spans:
        assert w.parent_id is not None, f"worker span {w.span_id} should have a parent"
        parent = next((s for s in spans if s.span_id == w.parent_id), None)
        assert parent is not None, (
            f"worker parent {w.parent_id} not found in trace"
        )
        assert parent.name.startswith("agent.iteration/NexusProver/"), (
            f"worker {w.span_id} parent is {parent.name}, expected agent.iteration/NexusProver/N"
        )

        assert parent.parent_id == roots[0].span_id, (
            f"iteration {parent.name} parent is {parent.parent_id}, expected root {roots[0].span_id}"
        )

def test_trace_ttl_expiry_triggers_noop_span_degradation(tmp_path):

    import os
    import time as _time

    from mlflow.tracing.trace_manager import InMemoryTraceManager
    from miniformalizer.agent_sdk.observers import MLflowObserver

    _saved_timeout = os.environ.get("MLFLOW_TRACE_TIMEOUT_SECONDS")
    _saved_ttl = os.environ.get("MLFLOW_TRACE_BUFFER_TTL_SECONDS")
    os.environ["MLFLOW_TRACE_TIMEOUT_SECONDS"] = "1"

    os.environ.pop("MLFLOW_TRACE_BUFFER_TTL_SECONDS", None)

    try:
        InMemoryTraceManager.reset()
        mlflow.tracing.disable()
        mlflow.tracing.provider.reset()
        mlflow.tracing.enable()

        mlflow.set_tracking_uri(f"sqlite:///{tmp_path / 'mlflow.db'}")
        mlflow.set_experiment("ttl_expiry")
        obs = MLflowObserver(mlflow=mlflow, experiment_name="ttl_expiry")

        sess = Session()
        sess.state["session_id"] = "ttl-expiry-test"

        async def go():
            await obs.on_event(
                IterationStart(author="W", iteration=1), sess
            )

            await asyncio.to_thread(_time.sleep, 2.5)

            await obs.on_event(
                IterationStart(author="W", iteration=2), sess
            )

            run = obs._runs.get(id(sess))
            assert run is not None, "run should still be tracked"
            assert run.get("_trace_degraded"), (
                "run should be marked _trace_degraded after TTL expiry"
            )

            tool_calls_before = run.get("tool_calls", 0)
            await obs.on_event(
                ToolCall(author="W", name="search", call_id="c1",
                         arguments='{"q":"x"}'),
                sess,
            )
            await obs.on_event(
                ToolResult(author="W", call_id="c1", name="search",
                           response="found"),
                sess,
            )
            assert run.get("tool_calls") == tool_calls_before, (
                "tool span should be skipped when trace is degraded"
            )

            await obs.on_event(
                Final(author="W", text="ok", is_error=False), sess
            )

        asyncio.run(go())
    finally:

        if _saved_timeout is not None:
            os.environ["MLFLOW_TRACE_TIMEOUT_SECONDS"] = _saved_timeout
        else:
            os.environ.pop("MLFLOW_TRACE_TIMEOUT_SECONDS", None)
        if _saved_ttl is not None:
            os.environ["MLFLOW_TRACE_BUFFER_TTL_SECONDS"] = _saved_ttl

        InMemoryTraceManager.reset()
        mlflow.tracing.disable()
        mlflow.tracing.provider.reset()
        mlflow.tracing.enable()
