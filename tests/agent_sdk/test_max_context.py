from __future__ import annotations

import asyncio

from miniformalizer.agent_sdk.agent import Agent, classify_llm_exception
from miniformalizer.agent_sdk.events import (
    Final,
    StopChunk,
    ToolCallDeltaChunk,
    UsageChunk,
)
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

class _LoopingLLM(LLMBackend):


    def __init__(self, prompt_tokens: int) -> None:
        self.calls = 0
        self.prompt_tokens = prompt_tokens

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        raise AssertionError("stream() should be used")

    async def stream(self, messages, tools=None, **kwargs):
        self.calls += 1
        yield ToolCallDeltaChunk(
            index=0, call_id=f"c{self.calls}", name="noop", arguments="{}"
        )
        yield UsageChunk(prompt_tokens=self.prompt_tokens, completion_tokens=1)
        yield StopChunk(reason="tool_calls")

def noop() -> str:

    return "ok"

def _finals(agent: Agent, prompt: str) -> list[Final]:
    async def go() -> list[Final]:
        return [e async for e in agent.run(prompt) if isinstance(e, Final)]

    return asyncio.run(go())

def test_max_context_stops_run_with_budget_kind() -> None:

    agent = Agent(
        name="ctx",
        instruction="x",
        llm=_LoopingLLM(prompt_tokens=5000),
        tools=[noop],
        max_iterations=50,
        max_context_tokens=1000,
    )
    final = _finals(agent, "go")[-1]
    assert final.is_error
    assert final.error_kind == "max_context"

    assert agent.total_turns < 50

def test_no_cap_runs_to_iteration_limit() -> None:

    agent = Agent(
        name="ctx",
        instruction="x",
        llm=_LoopingLLM(prompt_tokens=5000),
        tools=[noop],
        max_iterations=3,
        max_context_tokens=None,
    )
    final = _finals(agent, "go")[-1]
    assert final.is_error
    assert final.error_kind == "max_iterations"

def test_classify_llm_exception() -> None:
    overflow = Exception(
        "This model's maximum context length is 8192 tokens, however you "
        "requested 9000 tokens"
    )
    assert classify_llm_exception(overflow) == "context_overflow"
    assert classify_llm_exception(Exception("connection reset by peer")) == (
        "llm_exception"
    )
