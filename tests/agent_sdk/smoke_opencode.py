from __future__ import annotations

import asyncio
import json
import sys
import threading
import typing as t
from http.server import BaseHTTPRequestHandler, HTTPServer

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
    OpenCodeAgent,
    OpenCodeParser,
)
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

_CANNED_PARTS: list[dict] = [
    {
        "id": "ss1", "sessionID": "s1", "messageID": "m1",
        "type": "step-start",
    },
    {
        "id": "r1", "sessionID": "s1", "messageID": "m1",
        "type": "reasoning",
        "text": "Let me calculate 2+2.",
        "time": {"start": 1, "end": 2},
    },
    {
        "id": "t1", "sessionID": "s1", "messageID": "m1",
        "type": "tool", "callID": "call_1", "tool": "Bash",
        "state": {
            "status": "running",
            "input": {"command": "echo $((2+2))"},
            "title": "Running echo...",
            "time": {"start": 2},
        },
    },
    {
        "id": "t1", "sessionID": "s1", "messageID": "m1",
        "type": "tool", "callID": "call_1", "tool": "Bash",
        "state": {
            "status": "completed",
            "input": {"command": "echo $((2+2))"},
            "output": "4",
            "title": "echo $((2+2))",
            "time": {"start": 2, "end": 3},
        },
    },
    {
        "id": "sf1", "sessionID": "s1", "messageID": "m1",
        "type": "step-finish",
        "reason": "tool_use",
        "cost": 0.01,
        "tokens": {"input": 100, "output": 50, "reasoning": 20,
                    "cache": {"read": 0, "write": 0}},
    },
    {
        "id": "ss2", "sessionID": "s1", "messageID": "m1",
        "type": "step-start",
    },
    {
        "id": "tx2", "sessionID": "s1", "messageID": "m1",
        "type": "text",
        "text": "The answer is 4.",
    },
    {
        "id": "sf2", "sessionID": "s1", "messageID": "m1",
        "type": "step-finish",
        "reason": "end_turn",
        "cost": 0.005,
        "tokens": {"input": 150, "output": 20, "reasoning": 0,
                    "cache": {"read": 0, "write": 0}},
    },
]

class _MockOpenCodeHandler(BaseHTTPRequestHandler):


    _parts: list[dict] = _CANNED_PARTS
    _session_counter = 0

    def do_GET(self) -> None:
        if self.path == "/global/health":
            self._json(200, {"healthy": True, "version": "1.0.0"})
        else:
            self._json(404, {})

    def do_POST(self) -> None:
        if self.path == "/session":
            _MockOpenCodeHandler._session_counter += 1
            self._json(200, {
                "id": f"session-{self._session_counter}",
                "title": "test",
                "projectID": "p1",
                "directory": "/tmp",
                "version": "1.0.0",
                "time": {"created": 0, "updated": 0},
            })
        elif self.path.startswith("/session/") and self.path.endswith("/message"):
            self._json(200, {
                "info": {
                    "id": "msg-1",
                    "sessionID": "s1",
                    "role": "assistant",
                    "time": {"created": 1, "completed": 2},
                    "parentID": "u1",
                    "modelID": "claude-sonnet-4-20250514",
                    "providerID": "anthropic",
                    "mode": "general",
                    "path": {"cwd": "/tmp", "root": "/tmp"},
                    "cost": 0.015,
                    "tokens": {"input": 250, "output": 70, "reasoning": 20,
                               "cache": {"read": 0, "write": 0}},
                },
                "parts": self._parts,
            })
        else:
            self._json(404, {})

    def do_DELETE(self) -> None:
        self._json(200, {})

    def _json(self, code: int, body: dict | list) -> None:
        data = json.dumps(body).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args: t.Any) -> None:
        pass

def _start_mock_server() -> tuple[HTTPServer, str]:

    server = HTTPServer(("127.0.0.1", 0), _MockOpenCodeHandler)
    port = server.socket.getsockname()[1]
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    return server, f"http://127.0.0.1:{port}"

async def _run_parser_smoke() -> None:
    parser = OpenCodeParser()

    step_count = 0
    assistant_count = 0
    tool_calls: list[ToolCall] = []
    tool_results: list[ToolResult] = []
    final_text = ""

    async for event in parser.parse_parts(_CANNED_PARTS, author="test"):
        if isinstance(event, IterationStart):
            step_count += 1
        elif isinstance(event, AssistantMessage):
            assistant_count += 1
        elif isinstance(event, ToolCall):
            tool_calls.append(event)
        elif isinstance(event, ToolResult):
            tool_results.append(event)
        elif isinstance(event, Final):
            final_text = event.text

    assert step_count == 2, f"expected 2 steps, got {step_count}"
    assert assistant_count == 2, f"expected 2 assistant messages, got {assistant_count}"
    assert len(tool_calls) == 1, f"expected 1 tool call, got {len(tool_calls)}"
    assert tool_calls[0].name == "Bash"
    assert tool_calls[0].call_id == "call_1"
    assert len(tool_results) == 1, f"expected 1 tool result, got {len(tool_results)}"
    assert tool_results[0].name == "Bash"
    assert "4" in str(tool_results[0].response)
    assert final_text == "The answer is 4."

def test_opencode_parser() -> None:
    asyncio.run(_run_parser_smoke())

def test_opencode_agent_is_base_agent() -> None:
    agent = OpenCodeAgent(name="test", base_url="http://127.0.0.1:4096")
    assert isinstance(agent, BaseAgent)
    assert hasattr(agent, "name")
    assert hasattr(agent, "run")
    assert hasattr(agent, "aclose")

async def _run_agent_with_mock() -> None:
    server, base_url = _start_mock_server()
    try:
        agent = OpenCodeAgent(name="oc", base_url=base_url)

        saw_start = False
        saw_tool_call = False
        saw_tool_result = False
        saw_final = False
        final_text = ""

        async for event in agent.run("What is 2+2?"):
            if isinstance(event, IterationStart) and not saw_start:
                saw_start = True
                assert event.iteration == 1
            elif isinstance(event, ToolCall):
                saw_tool_call = True
            elif isinstance(event, ToolResult):
                saw_tool_result = True
            elif isinstance(event, Final):
                saw_final = True
                final_text = event.text

        assert saw_start
        assert saw_tool_call, "must see ToolCall from response"
        assert saw_tool_result, "must see ToolResult from response"
        assert saw_final
        assert "4" in final_text, f"Final text: {final_text!r}"
    finally:
        server.shutdown()

def test_opencode_agent_run() -> None:
    asyncio.run(_run_agent_with_mock())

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
                            "name": "opencode_calc",
                            "arguments": json.dumps({"prompt": "2+2"}),
                        },
                    }
                ],
            }
        else:
            msg = {
                "role": "assistant",
                "content": "The opencode agent says 4. Confirmed.",
            }
        return LLMResponse(
            message=msg,
            usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
        )

async def _run_subagent_with_opencode() -> None:
    server, base_url = _start_mock_server()
    try:
        child = OpenCodeAgent(name="opencode_calc", base_url=base_url)
        subagent_tool = SubagentTool(
            child, description="Ask the opencode agent."
        )

        supervisor = Agent(
            name="supervisor",
            instruction="Delegate math via opencode tool.",
            llm=_FakeSupervisorLLM(),
            tools=[subagent_tool],
            max_iterations=4,
        )

        saw_tool_call = False
        saw_tool_result = False
        final_text: str | None = None

        async for event in supervisor.run("What is 2+2?"):
            if isinstance(event, ToolCall) and event.name == "opencode_calc":
                saw_tool_call = True
            elif (
                isinstance(event, ToolResult)
                and event.name == "opencode_calc"
            ):
                saw_tool_result = True
                assert "4" in str(event.response), (
                    f"Subagent result: {event.response!r}"
                )
            elif isinstance(event, Final):
                final_text = event.text

        assert saw_tool_call
        assert saw_tool_result
        assert final_text
        assert "4" in final_text, f"Final: {final_text!r}"
    finally:
        server.shutdown()

def test_subagent_tool_wraps_opencode_agent() -> None:
    asyncio.run(_run_subagent_with_opencode())

async def _run_parser_no_steps() -> None:

    parts = [
        {
            "id": "tx1", "sessionID": "s1", "messageID": "m1",
            "type": "text", "text": "Hello.",
        },
    ]
    parser = OpenCodeParser()
    events = [e async for e in parser.parse_parts(parts, author="t")]
    assert len(events) == 1, f"expected 1 event (fallback Final), got {len(events)}"
    ev = events[0]
    assert isinstance(ev, Final)
    assert ev.text == "Hello."

def test_opencode_parser_no_steps() -> None:
    asyncio.run(_run_parser_no_steps())

if __name__ == "__main__":
    test_opencode_parser()
    test_opencode_agent_is_base_agent()
    test_opencode_agent_run()
    test_subagent_tool_wraps_opencode_agent()
    test_opencode_parser_no_steps()
    print("ok")
