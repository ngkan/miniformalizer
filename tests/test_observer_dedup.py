from __future__ import annotations

import asyncio
import typing as t

from miniformalizer.agent_sdk.agent import Agent, LoopAgent, ParallelAgent
from miniformalizer.agent_sdk.events import AgentEvent, ToolCall
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse
from miniformalizer.agent_sdk.events import UsageChunk
from miniformalizer.agent_sdk.observers import Observer
from miniformalizer.agent_sdk.session import Session

class StubBackend(LLMBackend):


    @property
    def model(self) -> str | None:
        return "stub/model-1"

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        usage = UsageChunk(prompt_tokens=10, completion_tokens=5)
        if messages and messages[-1].get("role") == "tool":
            return LLMResponse(message={"role": "assistant", "content": "done"}, usage=usage)
        return LLMResponse(
            message={
                "role": "assistant",
                "content": "",
                "tool_calls": [{
                    "id": "call_1",
                    "type": "function",
                    "function": {"name": "noop", "arguments": "{}"},
                }],
            },
            usage=usage,
        )

def noop() -> str:

    return "ok"

class CountingObserver(Observer):
    def __init__(self) -> None:
        self.tool_calls = 0

    async def on_event(self, event: AgentEvent, session: Session) -> None:
        if isinstance(event, ToolCall):
            self.tool_calls += 1

def _worker(obs: Observer) -> Agent:
    return Agent(
        name="worker",
        instruction="x",
        llm=StubBackend(),
        tools=[noop],
        observer=obs,
        max_iterations=4,
    )

def _drain(agent: t.Any, obs: CountingObserver) -> int:
    async def go() -> None:
        async for _ in agent.run("prove it", session=Session()):
            pass
    asyncio.run(go())
    return obs.tool_calls

def test_loop_agent_does_not_double_report_shared_observer():
    obs = CountingObserver()
    loop = LoopAgent(name="L", worker=_worker(obs), observer=obs, max_iterations=1)

    assert _drain(loop, obs) == 1

def test_parallel_agent_does_not_double_report_shared_observer():
    obs = CountingObserver()
    loops = [
        LoopAgent(name=f"L{i}", worker=_worker(obs), observer=obs, max_iterations=1)
        for i in (1, 2)
    ]
    parallel = ParallelAgent(name="P", agents=loops, strategy="wait_for_all", observer=obs)

    assert _drain(parallel, obs) == 2

def test_loop_agent_relays_when_worker_has_no_observer():

    obs = CountingObserver()
    worker = Agent(
        name="worker", instruction="x", llm=StubBackend(), tools=[noop],
        observer=None, max_iterations=4,
    )
    loop = LoopAgent(name="L", worker=worker, observer=obs, max_iterations=1)
    assert _drain(loop, obs) == 1
