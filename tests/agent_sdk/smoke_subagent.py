from __future__ import annotations

import asyncio
import json

from miniformalizer.agent_sdk.events import Final, ToolCall, ToolResult, UsageChunk
from miniformalizer.agent_sdk.agent import Agent, SubagentTool
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

class _ChildAgent:

    name = "calculator"

    async def run(self, prompt: str, *, session_kwargs=None, session=None):
        yield Final(author=self.name, text="The answer is 42.")

class _FakeSupervisorLLM(LLMBackend):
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
                            "name": "calculator",
                            "arguments": json.dumps({"prompt": "What is 6 * 7?"}),
                        },
                    }
                ],
            }
        else:
            msg = {
                "role": "assistant",
                "content": "The calculator says: The answer is 42. That confirms it.",
            }
        return LLMResponse(message=msg, usage=UsageChunk(prompt_tokens=1, completion_tokens=1))

async def _run_supervisor_loop() -> None:
    child = _ChildAgent()
    subagent_tool = SubagentTool(child, description="Ask the calculator a math question.")

    supervisor = Agent(
        name="supervisor",
        instruction="You are a supervisor. Delegate math to the calculator.",
        llm=_FakeSupervisorLLM(),
        tools=[subagent_tool],
        max_iterations=4,
    )

    saw_tool_call = False
    saw_tool_result = False
    final_text: str | None = None

    async for event in supervisor.run("What is 6 times 7?"):
        if isinstance(event, ToolCall) and event.name == "calculator":
            saw_tool_call = True
        elif isinstance(event, ToolResult) and event.name == "calculator":
            saw_tool_result = True
            assert "42" in str(event.response), f"Subagent result missing 42: {event.response!r}"
        elif isinstance(event, Final):
            final_text = event.text

    assert saw_tool_call, "supervisor never emitted a ToolCall for `calculator`"
    assert saw_tool_result, "supervisor never emitted a ToolResult for `calculator`"
    assert final_text is not None, "supervisor never emitted a Final event"
    assert "42" in final_text, f"Final text missing child's answer: {final_text!r}"

def test_subagent_tool_delegation() -> None:
    asyncio.run(_run_supervisor_loop())

if __name__ == "__main__":
    test_subagent_tool_delegation()
    print("ok")
