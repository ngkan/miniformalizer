from __future__ import annotations

import asyncio
import json
import sys
import typing as t

from miniformalizer.agent_sdk.agent import Agent, BaseAgent, SubagentTool
from miniformalizer.agent_sdk.events import (
    AgentEvent,
    AssistantMessage,
    Final,
    IterationStart,
    ToolCall,
    ToolResult,
    Usage,
    UsageChunk,
)
from miniformalizer.agent_sdk.external_agent import (
    CodexParser,
    ExternalAgent,
    ExternalAgentParser,
)
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

_CODEX_LINES: list[str] = [
    json.dumps({"type": "thread.started", "thread_id": "t1"}),

    json.dumps({"type": "turn.started"}),
    json.dumps({
        "type": "item.completed",
        "item": {
            "id": "i1", "type": "reasoning",
            "content": [
                {"type": "reasoning_text", "text": "I need to run echo."}
            ],
        },
    }),
    json.dumps({
        "type": "item.completed",
        "item": {
            "id": "i2", "type": "function_call", "call_id": "c1",
            "name": "shell", "arguments": '{"command": "echo 42"}',
        },
    }),
    json.dumps({
        "type": "item.completed",
        "item": {
            "id": "i3", "type": "function_call_output",
            "call_id": "c1", "output": "42",
        },
    }),
    json.dumps({
        "type": "turn.completed",
        "usage": {"input_tokens": 80, "output_tokens": 30},
    }),

    json.dumps({"type": "turn.started"}),
    json.dumps({
        "type": "item.completed",
        "item": {
            "id": "i4", "type": "message", "role": "assistant",
            "content": [
                {"type": "output_text", "text": "The answer is 42."}
            ],
        },
    }),
    json.dumps({
        "type": "turn.completed",
        "usage": {"input_tokens": 100, "output_tokens": 20},
    }),
]

class _FakeParser(ExternalAgentParser):
    def __init__(self, events: list[AgentEvent] | None = None) -> None:
        self.events: list[AgentEvent] = list(events or [])

    async def parse(
        self, lines: t.AsyncIterator[str], *, author: str
    ) -> t.AsyncIterator[AgentEvent]:
        for ev in self.events:
            yield ev

def _noop_cmd() -> list[str]:
    return [sys.executable, "-c", "print('ok')"]

async def _run_codex_parser() -> None:
    parser = CodexParser()

    it_count = 0
    tool_calls: list[ToolCall] = []
    tool_results: list[ToolResult] = []
    assistant_count = 0
    final_text = ""

    async def _lines() -> t.AsyncIterator[str]:
        for line in _CODEX_LINES:
            yield line

    async for event in parser.parse(_lines(), author="codex"):
        if isinstance(event, IterationStart):
            it_count += 1
        elif isinstance(event, AssistantMessage):
            assistant_count += 1
        elif isinstance(event, ToolCall):
            tool_calls.append(event)
        elif isinstance(event, ToolResult):
            tool_results.append(event)
        elif isinstance(event, Final):
            final_text = event.text

    assert it_count == 2, f"expected 2 turns, got {it_count}"
    assert assistant_count == 2, f"expected 2 AssistantMessages, got {assistant_count}"
    assert len(tool_calls) == 1, f"expected 1 ToolCall, got {len(tool_calls)}"
    assert tool_calls[0].name == "shell"
    assert tool_calls[0].call_id == "c1"
    assert tool_calls[0].arguments == {"command": "echo 42"}
    assert len(tool_results) == 1, f"expected 1 ToolResult, got {len(tool_results)}"
    assert tool_results[0].name == "shell"
    assert tool_results[0].call_id == "c1"
    assert "42" in str(tool_results[0].response)
    assert final_text == "The answer is 42."

def test_codex_parser() -> None:
    asyncio.run(_run_codex_parser())

async def _run_codex_parser_failed() -> None:
    lines = [
        json.dumps({"type": "thread.started", "thread_id": "t1"}),
        json.dumps({"type": "turn.started"}),
        json.dumps({
            "type": "item.completed",
            "item": {
                "id": "i1", "type": "function_call", "call_id": "c1",
                "name": "bad_tool", "arguments": '{"x": 1}',
            },
        }),
        json.dumps({
            "type": "item.completed",
            "item": {
                "id": "i2", "type": "function_call_output",
                "call_id": "c1", "output": "error: not found",
            },
        }),
        json.dumps({"type": "turn.completed"}),
        json.dumps({"type": "turn.started"}),
        json.dumps({
            "type": "turn.failed",
            "error": {"message": "API key invalid"},
        }),
    ]

    parser = CodexParser()
    final_text = ""

    async def _lines() -> t.AsyncIterator[str]:
        for line in lines:
            yield line

    async for event in parser.parse(_lines(), author="codex"):
        if isinstance(event, Final):
            final_text = event.text

    assert "API key invalid" in final_text, f"Final text: {final_text!r}"

def test_codex_parser_failed() -> None:
    asyncio.run(_run_codex_parser_failed())

def test_codex_parser_is_external_parser() -> None:
    parser = CodexParser()
    assert isinstance(parser, ExternalAgentParser)

class _FakeCodexParser(ExternalAgentParser):


    async def parse(self, lines, *, author):
        yield Final(author=author, text="42")

async def _run_external_with_codex_parser() -> None:
    agent = ExternalAgent(
        name="codex",
        command=_noop_cmd(),
        parser=_FakeCodexParser(),
    )

    saw_final = False
    async for event in agent.run("What is 6 * 7?"):
        if isinstance(event, Final):
            saw_final = True
            assert event.text == "42"

    assert saw_final

def test_external_agent_with_codex_parser() -> None:
    asyncio.run(_run_external_with_codex_parser())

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
                            "name": "codex_agent",
                            "arguments": json.dumps({"prompt": "What is 6 * 7?"}),
                        },
                    }
                ],
            }
        else:
            msg = {
                "role": "assistant",
                "content": "Codex says 42. Confirmed.",
            }
        return LLMResponse(
            message=msg,
            usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
        )

async def _run_subagent_with_codex() -> None:
    child = ExternalAgent(
        name="codex_agent",
        command=_noop_cmd(),
        parser=_FakeCodexParser(),
    )
    subagent_tool = SubagentTool(
        child, description="Ask the Codex agent."
    )

    supervisor = Agent(
        name="supervisor",
        instruction="Delegate to codex via tool call.",
        llm=_FakeSupervisorLLM(),
        tools=[subagent_tool],
        max_iterations=4,
    )

    saw_tool_call = False
    saw_tool_result = False
    final_text: str | None = None

    async for event in supervisor.run("What is 6 * 7?"):
        if isinstance(event, ToolCall) and event.name == "codex_agent":
            saw_tool_call = True
        elif isinstance(event, ToolResult) and event.name == "codex_agent":
            saw_tool_result = True
            assert "42" in str(event.response)
        elif isinstance(event, Final):
            final_text = event.text

    assert saw_tool_call
    assert saw_tool_result
    assert final_text
    assert "42" in final_text

def test_subagent_tool_wraps_codex_agent() -> None:
    asyncio.run(_run_subagent_with_codex())

if __name__ == "__main__":
    test_codex_parser()
    test_codex_parser_failed()
    test_codex_parser_is_external_parser()
    test_external_agent_with_codex_parser()
    test_subagent_tool_wraps_codex_agent()
    print("ok")
