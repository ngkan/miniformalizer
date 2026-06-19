from __future__ import annotations

import asyncio
import json

from miniformalizer.agent_sdk.events import Final, ToolCall, ToolResult, UsageChunk
from miniformalizer.agent_sdk.agent import Agent
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

class _FakeLLM(LLMBackend):


    def __init__(self) -> None:
        self.calls = 0

    async def complete(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs,
    ) -> LLMResponse:
        self.calls += 1
        if self.calls == 1:
            msg = {
                "role": "assistant",
                "content": None,
                "tool_calls": [
                    {
                        "id": "call_1",
                        "type": "function",
                        "function": {
                            "name": "add",
                            "arguments": json.dumps({"a": 2, "b": 3}),
                        },
                    }
                ],
            }
        else:
            msg = {
                "role": "assistant",
                "content": "The sum of 2 and 3 is 5.",
            }
        return LLMResponse(message=msg, usage=UsageChunk(prompt_tokens=1, completion_tokens=1))

def add(a: int, b: int) -> int:

    return a + b

async def _run_agent_loop() -> None:
    agent = Agent(
        name="smoke",
        instruction="You are a calculator. Use the add tool.",
        llm=_FakeLLM(),
        tools=[add],
        max_iterations=4,
    )

    saw_tool_call = False
    saw_tool_result = False
    final_text: str | None = None

    async for event in agent.run("What is 2 + 3?"):
        if isinstance(event, ToolCall) and event.name == "add":
            saw_tool_call = True
        elif isinstance(event, ToolResult) and event.name == "add":
            saw_tool_result = True
            assert str(event.response).strip() == "5", event.response
        elif isinstance(event, Final):
            final_text = event.text

    assert saw_tool_call, "agent never emitted a ToolCall for `add`"
    assert saw_tool_result, "agent never emitted a ToolResult for `add`"
    assert final_text is not None, "agent never emitted a Final event"
    assert "5" in final_text, f"Final text missing the result: {final_text!r}"

def test_agent_loop_round_trips_a_tool_call() -> None:
    asyncio.run(_run_agent_loop())

if __name__ == "__main__":
    test_agent_loop_round_trips_a_tool_call()
    print("ok")
