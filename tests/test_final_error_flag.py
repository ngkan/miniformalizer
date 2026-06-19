from __future__ import annotations

import asyncio
from typing import AsyncIterator

import pytest

from miniformalizer.agent_sdk.agent import (
    Agent,
    BaseAgent,
    LoopAgent,
)
from miniformalizer.agent_sdk.events import (
    AgentEvent,
    Final,
    IterationStart,
    StopChunk,
    TextDeltaChunk,
    UsageChunk,
)
from miniformalizer.agent_sdk.llm import LLMBackend
from miniformalizer.agent_sdk.session import Session

class _StaticLLM:


    def __init__(self, text: str = "hi") -> None:
        self._text = text

    async def stream(self, *, messages, tools, **_kwargs):
        yield TextDeltaChunk(text=self._text)
        yield UsageChunk(prompt_tokens=1, completion_tokens=1)
        yield StopChunk(reason="stop")

class _RaisingLLM:


    async def stream(self, *, messages, tools, **_kwargs):
        raise RuntimeError("kaboom")
        yield

class _LoopingLLM:


    async def stream(self, *, messages, tools, **_kwargs):
        yield TextDeltaChunk(text="")
        yield StopChunk(reason="stop")

async def _collect(agent: BaseAgent, prompt: str) -> list[AgentEvent]:
    return [ev async for ev in agent.run(prompt)]

def _final(events: list[AgentEvent]) -> Final:
    finals = [ev for ev in events if isinstance(ev, Final)]
    assert finals, "no Final emitted"
    return finals[-1]

def test_successful_final_is_not_error():
    agent = Agent(
        name="a", instruction="i", llm=_StaticLLM(text="hello"), max_iterations=1
    )
    final = _final(asyncio.run(_collect(agent, "go")))
    assert final.text == "hello"
    assert final.is_error is False
    assert final.error_kind is None

def test_llm_exception_marks_final_as_error():
    agent = Agent(
        name="a", instruction="i", llm=_RaisingLLM(), max_iterations=3
    )
    final = _final(asyncio.run(_collect(agent, "go")))
    assert final.is_error is True
    assert final.error_kind == "llm_exception"
    assert "kaboom" in final.text

def test_max_iterations_marks_final_as_error():

    class _ToolCallingLLM:
        async def stream(self, *, messages, tools, **_kwargs):

            from miniformalizer.agent_sdk.events import ToolCallDeltaChunk
            yield ToolCallDeltaChunk(
                index=0, call_id="c1", name="nope", arguments="{}"
            )
            yield StopChunk(reason="tool_calls")

    agent = Agent(
        name="a",
        instruction="i",
        llm=_ToolCallingLLM(),
        max_iterations=2,
    )
    final = _final(asyncio.run(_collect(agent, "go")))
    assert final.is_error is True
    assert final.error_kind == "max_iterations"

def test_loop_agent_propagates_worker_error():
    class _ErrorWorker(BaseAgent):
        def __init__(self) -> None:
            super().__init__()
            self.observer = None
            self.name = "worker"

        async def run(
            self,
            prompt: str,
            *,
            session_kwargs: dict | None = None,
            session: Session | None = None,
        ) -> AsyncIterator[AgentEvent]:
            yield IterationStart(author=self.name, iteration=1)
            yield Final(
                author=self.name,
                text="(max_iterations reached)",
                is_error=True,
                error_kind="max_iterations",
            )

    loop = LoopAgent(name="loop", worker=_ErrorWorker(), max_iterations=1)
    final = _final(asyncio.run(_collect(loop, "go")))
    assert final.is_error is True
    assert final.error_kind == "max_iterations"
