from __future__ import annotations

import asyncio
import json
import tempfile
from pathlib import Path

from miniformalizer.agent_sdk.observers import (
    CompositeObserver,
    JsonlObserver,
    MLflowObserver,
    Observer,
)
from miniformalizer.agent_sdk.agent import Agent
from miniformalizer.agent_sdk.events import (
    AssistantMessage,
    Final,
    IterationStart,
    StopChunk,
    TextDeltaChunk,
    ToolCall,
    ToolCallDeltaChunk,
    ToolResult,
    Usage,
    UsageChunk,
)
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse
from miniformalizer.agent_sdk.session import Session

def _test_jsonl_single_event() -> None:
    async def _run() -> None:
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "events.jsonl"
            obs = JsonlObserver(path)
            session = Session(trace_id="trace-1", span_id="span-1")

            await obs.on_event(IterationStart(author="bot", iteration=1), session)

            lines = path.read_text().strip().split("\n")
            assert len(lines) == 1
            record = json.loads(lines[0])
            assert record["type"] == "IterationStart"
            assert record["author"] == "bot"
            assert record["iteration"] == 1
            assert record["trace_id"] == "trace-1"
            assert record["span_id"] == "span-1"
            assert "timestamp" in record

    asyncio.run(_run())

def test_jsonl_single_event() -> None:
    _test_jsonl_single_event()

def _test_jsonl_multiple_events() -> None:
    async def _run() -> None:
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "events.jsonl"
            obs = JsonlObserver(path)
            session = Session(trace_id="t1")

            await obs.on_event(IterationStart(author="bot", iteration=1), session)
            await obs.on_event(
                ToolCall(
                    author="bot",
                    call_id="call-1",
                    name="add",
                    arguments={"a": 2, "b": 3},
                ),
                session,
            )
            await obs.on_event(
                ToolResult(
                    author="bot",
                    call_id="call-1",
                    name="add",
                    response="5",
                    is_error=False,
                ),
                session,
            )
            await obs.on_event(Final(author="bot", text="5"), session)

            lines = path.read_text().strip().split("\n")
            assert len(lines) == 4

            types = [json.loads(l)["type"] for l in lines]
            assert types == ["IterationStart", "ToolCall", "ToolResult", "Final"]

    asyncio.run(_run())

def test_jsonl_multiple_events() -> None:
    _test_jsonl_multiple_events()

def _test_jsonl_creates_parent_dirs() -> None:
    async def _run() -> None:
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "deep" / "nested" / "dir" / "events.jsonl"
            obs = JsonlObserver(path)
            await obs.on_event(Final(author="bot", text="done"), Session())

            assert path.exists()
            lines = path.read_text().strip().split("\n")
            assert len(lines) == 1

    asyncio.run(_run())

def test_jsonl_creates_parent_dirs() -> None:
    _test_jsonl_creates_parent_dirs()

def _test_jsonl_none_trace_context() -> None:
    async def _run() -> None:
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "events.jsonl"
            obs = JsonlObserver(path)
            await obs.on_event(Final(author="bot", text="ok"), Session())

            record = json.loads(path.read_text().strip())
            assert record["trace_id"] is None
            assert record["span_id"] is None

    asyncio.run(_run())

def test_jsonl_none_trace_context() -> None:
    _test_jsonl_none_trace_context()

def _test_jsonl_flush_after() -> None:
    async def _run() -> None:
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "events.jsonl"
            obs = JsonlObserver(path, flush_after=10)
            session = Session()

            for i in range(25):
                await obs.on_event(
                    IterationStart(author="bot", iteration=i), session
                )

            lines = path.read_text().strip().split("\n")
            assert len(lines) == 25

    asyncio.run(_run())

def test_jsonl_flush_after() -> None:
    _test_jsonl_flush_after()

def _test_jsonl_complex_event_fields() -> None:
    async def _run() -> None:
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "events.jsonl"
            obs = JsonlObserver(path)
            session = Session(trace_id="trace-x")

            await obs.on_event(
                Usage(author="bot", prompt_tokens=100, completion_tokens=50),
                session,
            )

            lines = path.read_text().strip().split("\n")
            record = json.loads(lines[0])
            assert record["type"] == "Usage"
            assert record["prompt_tokens"] == 100
            assert record["completion_tokens"] == 50

    asyncio.run(_run())

def test_jsonl_complex_event_fields() -> None:
    _test_jsonl_complex_event_fields()

class _MockObserver(Observer):
    def __init__(self) -> None:
        self.events: list[str] = []

    async def on_event(self, event, session) -> None:
        self.events.append(type(event).__name__)

def _test_composite_fan_out() -> None:
    async def _run() -> None:
        a = _MockObserver()
        b = _MockObserver()
        obs = CompositeObserver(a, b)
        session = Session()

        await obs.on_event(IterationStart(author="bot", iteration=1), session)
        await obs.on_event(Final(author="bot", text="done"), session)

        assert a.events == ["IterationStart", "Final"]
        assert b.events == ["IterationStart", "Final"]

    asyncio.run(_run())

def test_composite_fan_out() -> None:
    _test_composite_fan_out()

def _test_composite_mixed() -> None:
    async def _run() -> None:
        fn_calls: list[str] = []
        obs_calls: list[str] = []

        async def _fn(event, session) -> None:
            fn_calls.append(type(event).__name__)

        class _Obs(Observer):
            async def on_event(self, event, session) -> None:
                obs_calls.append(type(event).__name__)

        composite = CompositeObserver(_Obs(), _fn)
        await composite.on_event(Final(author="bot", text="ok"), Session())

        assert fn_calls == ["Final"]
        assert obs_calls == ["Final"]

    asyncio.run(_run())

def test_composite_mixed() -> None:
    _test_composite_mixed()

class _ObserverFakeLLM(LLMBackend):


    def __init__(self) -> None:
        self.calls = 0

    async def complete(
        self, messages: list[dict], tools: list[dict] | None = None, **kwargs
    ) -> LLMResponse:
        self.calls += 1
        if self.calls == 1:
            return LLMResponse(
                message={
                    "role": "assistant",
                    "content": None,
                    "tool_calls": [
                        {
                            "id": "call-1",
                            "type": "function",
                            "function": {
                                "name": "add",
                                "arguments": '{"a": 2, "b": 3}',
                            },
                        }
                    ],
                },
                usage=UsageChunk(prompt_tokens=10, completion_tokens=5),
            )
        return LLMResponse(
            message={"role": "assistant", "content": "5"},
            usage=UsageChunk(prompt_tokens=15, completion_tokens=3),
        )

    async def stream(self, messages, tools=None, **kwargs):
        resp = await self.complete(messages, tools, **kwargs)
        msg = resp.message
        content = msg.get("content") or ""
        for ch in content:
            yield TextDeltaChunk(text=ch)
        for tc in msg.get("tool_calls") or []:
            yield ToolCallDeltaChunk(
                index=0,
                call_id=tc["id"],
                name=tc["function"]["name"],
                arguments=tc["function"]["arguments"],
            )
        yield resp.usage
        yield StopChunk(reason="stop")

def add(a: int, b: int) -> str:

    return str(a + b)

def _test_agent_with_jsonl_observer() -> None:
    async def _run() -> None:
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "agent_events.jsonl"
            obs = JsonlObserver(path)
            session = Session(trace_id="trace-42")

            agent = Agent(
                name="test-agent",
                instruction="You are a helpful assistant.",
                llm=_ObserverFakeLLM(),
                tools=[add],
                observer=obs,
            )

            events: list[str] = []
            async for ev in agent.run("What is 2+3?", session=session):
                events.append(type(ev).__name__)

            assert events[0] == "IterationStart"
            assert "ToolCall" in events
            assert "ToolResult" in events
            assert events[-1] == "Final"

            lines = path.read_text().strip().split("\n")
            line_types = [json.loads(l)["type"] for l in lines]
            assert "IterationStart" in line_types
            assert "ToolCall" in line_types
            assert "ToolResult" in line_types
            assert "Usage" in line_types
            assert "Final" in line_types

            for line in lines:
                record = json.loads(line)
                assert record["trace_id"] == "trace-42"

    asyncio.run(_run())

def test_agent_with_jsonl_observer() -> None:
    _test_agent_with_jsonl_observer()

class _FakeLiveSpan:
    def __init__(self, name: str, trace_id: str, span_id: str, parent_id: str | None = None) -> None:
        self.name = name
        self.trace_id = trace_id
        self.span_id = span_id
        self.parent_id = parent_id
        self._attrs: dict[str, Any] = {}
        self._inputs: dict[str, Any] = {}
        self._outputs: dict[str, Any] = {}
        self._status: str = "OK"
        self._ended = False

        self._span = self

    def set_attribute(self, key: str, value: Any) -> None:
        self._attrs[key] = value

    def set_attributes(self, attrs: dict[str, Any]) -> None:
        self._attrs.update(attrs)

    def set_inputs(self, inputs: dict[str, Any]) -> None:
        self._inputs.update(inputs)

    def set_outputs(self, outputs: dict[str, Any]) -> None:
        self._outputs.update(outputs)

    def set_status(self, status: str) -> None:
        self._status = status

    def record_exception(self, exc: Exception) -> None:
        pass

    def end(self) -> None:
        self._ended = True

class _FakeSpanCM:
    def __init__(self, span: _FakeLiveSpan) -> None:
        self._span = span

    def __enter__(self) -> _FakeLiveSpan:
        return self._span

    def __exit__(self, *args: Any) -> None:
        self._span._ended = True

class _FakeMLflowRun:
    def __init__(self, run_id: str, experiment_id: str = "exp-1") -> None:
        self.info = type(
            "Info", (), {"run_id": run_id, "experiment_id": experiment_id}
        )()

class _FakeMLflowClient:


    def __init__(self, fake: "_FakeMLflow") -> None:
        self._fake = fake

    def get_experiment_by_name(self, name: str) -> Any:
        return self._fake.experiments.get(name)

    def create_experiment(self, name: str) -> str:
        exp_id = f"exp-{len(self._fake.experiments) + 1}"
        self._fake.experiments[name] = type(
            "Exp", (), {"experiment_id": exp_id, "name": name}
        )()
        self._fake.events.append(("create_experiment", (name, exp_id), {}))
        return exp_id

    def create_run(
        self, experiment_id: str, run_name: str, tags: dict[str, Any] | None = None
    ) -> _FakeMLflowRun:
        self._fake._counter += 1
        run = _FakeMLflowRun(f"run-{self._fake._counter}", experiment_id=experiment_id)
        self._fake.events.append(
            ("create_run", (run.info.run_id,),
             {"experiment_id": experiment_id, "run_name": run_name, "tags": tags or {}})
        )
        return run

    def log_metric(self, run_id: str, key: str, value: Any) -> None:
        self._fake.events.append(("log_metric", (key, value), {"run_id": run_id}))

    def set_tag(self, run_id: str, key: str, value: Any) -> None:
        self._fake.events.append(("set_tag", (key, value), {"run_id": run_id}))

    def log_artifact(
        self, run_id: str, local_path: str, artifact_path: str | None = None
    ) -> None:
        self._fake.events.append(
            ("log_artifact", (local_path,), {"run_id": run_id, "artifact_path": artifact_path})
        )

    def set_terminated(self, run_id: str, status: str = "FINISHED") -> None:
        self._fake.events.append(("set_terminated", (status,), {"run_id": run_id}))

class _FakeMLflow:
    def __init__(self) -> None:
        self.events: list[tuple[str, tuple, dict]] = []
        self._active: _FakeMLflowRun | None = None
        self._counter = 0
        self._span_counter = 0
        self.spans: list[_FakeLiveSpan] = []
        self._openai_autolog_called = False
        self.experiments: dict[str, Any] = {}

    @property
    def openai(self) -> "_FakeMLflow":
        return self

    def autolog(self) -> None:
        self._openai_autolog_called = True

    def MlflowClient(self) -> _FakeMLflowClient:
        return _FakeMLflowClient(self)

    def set_experiment(self, name: str) -> None:
        self.events.append(("set_experiment", (name,), {}))

    def active_run(self) -> _FakeMLflowRun | None:
        return self._active

    def start_run(self, *, run_name: str, nested: bool = False) -> _FakeMLflowRun:
        self._counter += 1
        run = _FakeMLflowRun(f"run-{self._counter}")
        self._active = run
        self.events.append(("start_run", (), {"run_name": run_name, "nested": nested}))
        return run

    def start_span(
        self,
        name: str,
        span_type: str = "UNKNOWN",
        attributes: dict[str, Any] | None = None,
    ) -> _FakeSpanCM:
        self._span_counter += 1
        span = _FakeLiveSpan(
            name=name,
            trace_id=f"trace-{self._counter or 1}",
            span_id=f"span-{self._span_counter}",
        )
        if attributes:
            span.set_attributes(attributes)
        self.spans.append(span)
        return _FakeSpanCM(span)

def _test_mlflow_observer_run_per_agent_run() -> None:
    async def _run() -> None:
        fake = _FakeMLflow()

        MLflowObserver._autolog_called = False
        obs = MLflowObserver(
            mlflow=fake, experiment_name="exp", log_chat_artifact=False,
            enable_autolog=True,
        )
        session = Session()

        await obs.on_event(IterationStart(author="bot", iteration=1), session)
        await obs.on_event(ToolCall(author="bot", call_id="c1", name="add", arguments={}), session)
        await obs.on_event(ToolResult(author="bot", call_id="c1", name="add", response="3", is_error=False), session)
        await obs.on_event(Usage(author="bot", prompt_tokens=10, completion_tokens=5), session)
        await obs.on_event(IterationStart(author="bot", iteration=2), session)
        await obs.on_event(Usage(author="bot", prompt_tokens=20, completion_tokens=8), session)
        await obs.on_event(Final(author="bot", text="done", is_error=False, error_kind=None), session)

        kinds = [e[0] for e in fake.events]

        assert "create_run" in kinds
        assert kinds[-1] == "set_terminated"

        assert fake.events[-1][1][0] == "FINISHED"

        create = next(e for e in fake.events if e[0] == "create_run")
        assert create[2]["experiment_id"] == "exp-1"

        metrics = {e[1][0]: e[1][1] for e in fake.events if e[0] == "log_metric"}
        assert metrics["llm.prompt_tokens"] == 30
        assert metrics["llm.completion_tokens"] == 13
        assert metrics["agent.iterations"] == 2
        assert metrics["agent.tool_calls"] == 1

        assert create[2]["tags"]["agent.author"] == "bot"
        tags = {e[1][0]: e[1][1] for e in fake.events if e[0] == "set_tag"}
        assert tags["agent.final"] == "done"

        run_id = create[1][0]
        for e in fake.events:
            if e[0] in ("log_metric", "set_tag", "set_terminated", "log_artifact"):
                assert e[2].get("run_id") == run_id

        span_names = [s.name for s in fake.spans]
        assert "agent.run/bot" in span_names
        assert "tool/add" in span_names
        assert any("agent.iteration" in n for n in span_names)

        assert all(s._ended for s in fake.spans), [
            s.name for s in fake.spans if not s._ended
        ]

        assert fake._openai_autolog_called

    asyncio.run(_run())

def test_mlflow_observer_run_per_agent_run() -> None:
    _test_mlflow_observer_run_per_agent_run()

def _test_mlflow_observer_reasoning_bubble() -> None:


    async def _run() -> None:
        fake = _FakeMLflow()
        obs = MLflowObserver(mlflow=fake, experiment_name="exp", log_chat_artifact=False)
        s = Session()

        await obs.on_event(IterationStart(author="bot", iteration=1), s)
        s.append({"role": "user", "content": "what is 1+2?"})
        tc = ToolCall(author="bot", call_id="c1", name="add", arguments={"a": 1, "b": 2})
        s.append({"role": "assistant", "content": "Let me add."})
        await obs.on_event(
            AssistantMessage(
                author="bot", text="Let me add.", tool_calls=[tc],
                reasoning="The user wants 1+2; I'll call add.",
            ), s,
        )
        await obs.on_event(Final(author="bot", text="done", is_error=False, error_kind=None), s)

        iter_span = next(s for s in fake.spans if s.name.startswith("agent.iteration"))

        in_msgs = iter_span._inputs["messages"]
        assert all(
            isinstance(m.get("content"), str) for m in in_msgs if "reasoning" not in m
        )
        reasoning_bubble = in_msgs[-1]
        assert reasoning_bubble["role"] == "assistant"
        assert "The user wants 1+2" in str(reasoning_bubble["reasoning"])

        choice = iter_span._outputs["choices"][0]
        assert choice["message"]["content"] == "Let me add."
        assert choice["message"]["tool_calls"][0]["function"]["name"] == "add"
        assert choice["finish_reason"] == "tool_calls"

    asyncio.run(_run())

def test_mlflow_observer_reasoning_bubble() -> None:
    _test_mlflow_observer_reasoning_bubble()

def _test_mlflow_observer_nested_runs() -> None:


    async def _run() -> None:
        fake = _FakeMLflow()
        obs = MLflowObserver(mlflow=fake, experiment_name="exp", log_chat_artifact=False)

        parent = Session()
        await obs.on_event(IterationStart(author="parent", iteration=1), parent)
        parent_run_id = obs._runs[id(parent)]["run_id"]

        child = Session(state=dict(parent.state))
        await obs.on_event(IterationStart(author="child", iteration=1), child)
        await obs.on_event(Final(author="child", text="c", is_error=False, error_kind=None), child)
        await obs.on_event(Final(author="parent", text="p", is_error=False, error_kind=None), parent)

        creates = [e for e in fake.events if e[0] == "create_run"]
        child_create = next(e for e in creates if e[2]["run_name"] == "agent.run/child")
        assert child_create[2]["tags"]["mlflow.parentRunId"] == parent_run_id

    asyncio.run(_run())

def test_mlflow_observer_nested_runs() -> None:
    _test_mlflow_observer_nested_runs()
