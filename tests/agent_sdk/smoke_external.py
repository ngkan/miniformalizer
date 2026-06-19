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
from miniformalizer.agent_sdk.external_agent import ExternalAgent, ExternalAgentParser
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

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

def test_external_agent_is_base_agent() -> None:
    agent = ExternalAgent(
        name="test",
        command=_noop_cmd(),
        parser=_FakeParser(),
    )
    assert isinstance(agent, BaseAgent), "ExternalAgent must be a BaseAgent"
    assert hasattr(agent, "name")
    assert hasattr(agent, "run")
    assert hasattr(agent, "aclose")

async def _run_external_with_fake_parser() -> None:
    parser = _FakeParser(
        events=[
            IterationStart(author="test", iteration=1),
            AssistantMessage(author="test", text="thinking..."),
            ToolCall(
                author="test",
                call_id="call_1",
                name="calculator",
                arguments={"expr": "2+2"},
            ),
            Usage(author="test", prompt_tokens=10, completion_tokens=5),
            ToolResult(
                author="test",
                call_id="call_1",
                name="calculator",
                response="4",
            ),
            Final(author="test", text="The answer is 4."),
        ]
    )

    agent = ExternalAgent(
        name="test",
        command=_noop_cmd(),
        parser=parser,
    )

    saw_start = False
    saw_tool_call = False
    saw_tool_result = False
    saw_final = False
    final_text = ""

    async for event in agent.run("What is 2+2?"):
        if isinstance(event, IterationStart):
            saw_start = True
            assert event.author == "test"
            assert event.iteration == 1
        elif isinstance(event, ToolCall):
            saw_tool_call = True
            assert event.name == "calculator"
        elif isinstance(event, ToolResult):
            saw_tool_result = True
            assert "4" in str(event.response)
        elif isinstance(event, Final):
            saw_final = True
            final_text = event.text

    assert saw_start, "must yield IterationStart"
    assert saw_tool_call, "must yield ToolCall from parser"
    assert saw_tool_result, "must yield ToolResult from parser"
    assert saw_final, "must yield Final from parser"
    assert "4" in final_text, f"Final text wrong: {final_text!r}"

def test_external_agent_run_yields_events() -> None:
    asyncio.run(_run_external_with_fake_parser())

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
                            "name": "external_calc",
                            "arguments": json.dumps({"prompt": "2+2"}),
                        },
                    }
                ],
            }
        else:
            msg = {
                "role": "assistant",
                "content": "The external calculator says the answer is 4.0. That's confirmed.",
            }
        return LLMResponse(
            message=msg,
            usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
        )

async def _run_subagent_with_external() -> None:

    child_parser = _FakeParser(
        events=[Final(author="calc", text="4.0")]
    )
    child = ExternalAgent(
        name="external_calc",
        command=_noop_cmd(),
        parser=child_parser,
    )

    subagent_tool = SubagentTool(
        child, description="Ask the external calculator."
    )

    supervisor = Agent(
        name="supervisor",
        instruction="Delegate math to the external calculator via tool call.",
        llm=_FakeSupervisorLLM(),
        tools=[subagent_tool],
        max_iterations=4,
    )

    saw_tool_call = False
    saw_tool_result = False
    final_text: str | None = None

    async for event in supervisor.run("What is 2+2?"):
        if isinstance(event, ToolCall) and event.name == "external_calc":
            saw_tool_call = True
        elif isinstance(event, ToolResult) and event.name == "external_calc":
            saw_tool_result = True
            assert "4.0" in str(event.response), (
                f"Subagent result missing 4.0: {event.response!r}"
            )
        elif isinstance(event, Final):
            final_text = event.text

    assert saw_tool_call, "supervisor never called external_calc"
    assert saw_tool_result, "supervisor never got result from external_calc"
    assert final_text is not None, "supervisor never emitted Final"
    assert "4.0" in final_text, f"Final text missing answer: {final_text!r}"

def test_subagent_tool_wraps_external_agent() -> None:
    asyncio.run(_run_subagent_with_external())

async def _run_aclose_cleanup() -> None:

    agent = ExternalAgent(
        name="test",
        command=[sys.executable, "-c", "import time; time.sleep(30)"],
        parser=_FakeParser(events=[Final(author="test", text="unreachable")]),
    )

    run_task = asyncio.create_task(
        _collect_events(agent.run("sleep"))
    )

    await asyncio.sleep(0.2)

    await agent.aclose()
    assert agent._process is None or agent._process.returncode is not None, (
        "aclose should have terminated the process"
    )

    run_task.cancel()
    try:
        await run_task
    except asyncio.CancelledError:
        pass

async def _collect_events(
    gen: t.AsyncIterator[AgentEvent],
) -> list[AgentEvent]:
    events: list[AgentEvent] = []
    async for ev in gen:
        events.append(ev)
    return events

def test_aclose_terminates_process() -> None:
    asyncio.run(_run_aclose_cleanup())

async def _run_claude_parser_smoke() -> None:
    from miniformalizer.agent_sdk.external_agent import ClaudeCodeParser

    lines = [
        json.dumps({
            "type": "system",
            "subtype": "init",
            "message": "Claude Code initialized.",
        }),
        json.dumps({
            "type": "assistant",
            "message": {
                "id": "msg_1",
                "type": "message",
                "role": "assistant",
                "content": [
                    {"type": "text", "text": "Let me calculate that."},
                    {
                        "type": "tool_use",
                        "id": "toolu_001",
                        "name": "Bash",
                        "input": {"command": "echo $((2+2))"},
                    },
                ],
                "model": "claude-3-opus-20240229",
                "stop_reason": "tool_use",
                "usage": {"input_tokens": 50, "output_tokens": 30},
            },
        }),
        json.dumps({
            "type": "user",
            "message": {
                "role": "user",
                "content": [
                    {
                        "type": "tool_result",
                        "tool_use_id": "toolu_001",
                        "content": "4",
                        "is_error": False,
                    }
                ],
            },
        }),
        json.dumps({
            "type": "assistant",
            "message": {
                "id": "msg_2",
                "type": "message",
                "role": "assistant",
                "content": [
                    {"type": "text", "text": "The answer is 4."}
                ],
                "model": "claude-3-opus-20240229",
                "stop_reason": "end_turn",
                "usage": {"input_tokens": 100, "output_tokens": 20},
            },
        }),
    ]

    parser = ClaudeCodeParser()

    it_count = 0
    assistant_count = 0
    tool_calls: list[ToolCall] = []
    tool_results: list[ToolResult] = []
    final_text = ""

    async def _lines() -> t.AsyncIterator[str]:
        for line in lines:
            yield line

    async for event in parser.parse(_lines(), author="claude"):
        if isinstance(event, IterationStart):
            it_count += 1
        elif isinstance(event, AssistantMessage):
            assistant_count += 1
        elif isinstance(event, ToolCall):
            tool_calls.append(event)
        elif isinstance(event, ToolResult):
            tool_results.append(event)
        elif isinstance(event, Usage):
            pass
        elif isinstance(event, Final):
            final_text = event.text

    assert it_count == 2, f"expected 2 iterations, got {it_count}"
    assert assistant_count == 2, f"expected 2 assistant messages, got {assistant_count}"
    assert len(tool_calls) == 1, f"expected 1 tool call, got {len(tool_calls)}"
    assert tool_calls[0].name == "Bash", f"tool name: {tool_calls[0].name}"
    assert tool_calls[0].arguments == {"command": "echo $((2+2))"}
    assert len(tool_results) == 1, f"expected 1 tool result, got {len(tool_results)}"
    assert tool_results[0].name == "Bash", f"result name: {tool_results[0].name}"
    assert tool_results[0].call_id == "toolu_001"
    assert "4" in str(tool_results[0].response)
    assert final_text == "The answer is 4."
    assert parser._iteration == 2

def test_claude_code_parser() -> None:
    asyncio.run(_run_claude_parser_smoke())

if __name__ == "__main__":
    test_external_agent_is_base_agent()
    test_external_agent_run_yields_events()
    test_subagent_tool_wraps_external_agent()
    test_aclose_terminates_process()
    test_claude_code_parser()
    print("ok")
