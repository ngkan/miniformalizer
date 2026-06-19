from __future__ import annotations

import json
import typing as t

from fastapi.testclient import TestClient

from miniformalizer.agent_sdk.events import (
    LlmChunk,
    StopChunk,
    TextDeltaChunk,
    ToolCallDeltaChunk,
    UsageChunk,
)
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse
from miniformalizer.agent_sdk.proxy import create_proxy_app

class _FakeLLM(LLMBackend):


    def __init__(self, *, with_tool_call: bool = False) -> None:
        self.with_tool_call = with_tool_call
        self.last_messages: list[dict] | None = None
        self.last_tools: list[dict] | None = None

    async def complete(
        self, messages: list[dict], tools: list[dict] | None = None, **kwargs: t.Any
    ) -> LLMResponse:
        self.last_messages = messages
        self.last_tools = tools
        if self.with_tool_call:
            return LLMResponse(
                message={
                    "role": "assistant",
                    "content": None,
                    "tool_calls": [
                        {
                            "id": "call-1",
                            "type": "function",
                            "function": {"name": "add", "arguments": '{"a":2,"b":3}'},
                        }
                    ],
                },
                usage=UsageChunk(prompt_tokens=10, completion_tokens=5),
            )
        return LLMResponse(
            message={"role": "assistant", "content": "Hello, world."},
            usage=UsageChunk(prompt_tokens=7, completion_tokens=4),
        )

    async def stream(
        self, messages: list[dict], tools: list[dict] | None = None, **kwargs: t.Any
    ) -> t.AsyncIterator[LlmChunk]:
        self.last_messages = messages
        self.last_tools = tools
        if self.with_tool_call:
            yield ToolCallDeltaChunk(
                index=0, call_id="call-1", name="add", arguments='{"a":2,'
            )
            yield ToolCallDeltaChunk(
                index=0, call_id=None, name=None, arguments='"b":3}'
            )
            yield UsageChunk(prompt_tokens=10, completion_tokens=5)
            yield StopChunk(reason="tool_calls")
            return
        for piece in ("Hel", "lo, ", "world."):
            yield TextDeltaChunk(text=piece)
        yield UsageChunk(prompt_tokens=7, completion_tokens=4)
        yield StopChunk(reason="stop")

def test_openai_non_streaming_text() -> None:
    llm = _FakeLLM()
    log: list[dict] = []
    client = TestClient(create_proxy_app(llm, request_log=log.append))

    r = client.post("/v1/chat/completions", json={
        "model": "gpt-fake",
        "messages": [{"role": "user", "content": "hi"}],
    })
    assert r.status_code == 200
    body = r.json()
    assert body["object"] == "chat.completion"
    assert body["model"] == "gpt-fake"
    msg = body["choices"][0]["message"]
    assert msg["role"] == "assistant"
    assert msg["content"] == "Hello, world."
    assert body["choices"][0]["finish_reason"] == "stop"
    assert body["usage"] == {"prompt_tokens": 7, "completion_tokens": 4, "cached_tokens": 0, "total_tokens": 11}

    assert len(log) == 1
    assert log[0]["api"] == "openai"
    assert log[0]["stream"] is False
    assert log[0]["response_text"] == "Hello, world."

def test_openai_non_streaming_tool_call() -> None:
    llm = _FakeLLM(with_tool_call=True)
    client = TestClient(create_proxy_app(llm))

    r = client.post("/v1/chat/completions", json={
        "model": "gpt-fake",
        "messages": [{"role": "user", "content": "add 2+3"}],
        "tools": [{"type": "function", "function": {"name": "add"}}],
    })
    body = r.json()
    msg = body["choices"][0]["message"]
    assert body["choices"][0]["finish_reason"] == "tool_calls"
    assert msg["tool_calls"][0]["function"]["name"] == "add"
    assert msg["tool_calls"][0]["function"]["arguments"] == '{"a":2,"b":3}'

def _parse_sse_data(text: str) -> list[dict | str]:
    out: list[dict | str] = []
    for raw in text.split("\n\n"):
        for line in raw.splitlines():
            if line.startswith("data: "):
                payload = line[len("data: "):]
                if payload == "[DONE]":
                    out.append("[DONE]")
                else:
                    out.append(json.loads(payload))
    return out

def test_openai_streaming_text() -> None:
    llm = _FakeLLM()
    log: list[dict] = []
    client = TestClient(create_proxy_app(llm, request_log=log.append))

    with client.stream("POST", "/v1/chat/completions", json={
        "model": "gpt-fake",
        "messages": [{"role": "user", "content": "hi"}],
        "stream": True,
    }) as r:
        assert r.status_code == 200
        body = "".join(r.iter_text())

    events = _parse_sse_data(body)
    assert events[-1] == "[DONE]"
    text = "".join(
        e["choices"][0]["delta"].get("content", "")
        for e in events[:-1]
        if isinstance(e, dict) and e["choices"][0]["delta"].get("content")
    )
    assert text == "Hello, world."
    final = events[-2]
    assert isinstance(final, dict)
    assert final["choices"][0]["finish_reason"] == "stop"
    assert final.get("usage") == {"prompt_tokens": 7, "completion_tokens": 4, "cached_tokens": 0, "total_tokens": 11}
    assert log[0]["stream"] is True
    assert log[0]["response_text"] == "Hello, world."

def test_openai_streaming_tool_call() -> None:
    llm = _FakeLLM(with_tool_call=True)
    client = TestClient(create_proxy_app(llm))

    with client.stream("POST", "/v1/chat/completions", json={
        "model": "gpt-fake",
        "messages": [{"role": "user", "content": "add"}],
        "stream": True,
    }) as r:
        body = "".join(r.iter_text())

    events = _parse_sse_data(body)
    args = "".join(
        e["choices"][0]["delta"]["tool_calls"][0]["function"].get("arguments", "")
        for e in events[:-1]
        if isinstance(e, dict) and e["choices"][0]["delta"].get("tool_calls")
    )
    assert args == '{"a":2,"b":3}'
    final = events[-2]
    assert isinstance(final, dict)
    assert final["choices"][0]["finish_reason"] == "tool_calls"

def test_anthropic_non_streaming_text() -> None:
    llm = _FakeLLM()
    log: list[dict] = []
    client = TestClient(create_proxy_app(llm, request_log=log.append))

    r = client.post("/v1/messages", json={
        "model": "claude-fake",
        "system": "be brief",
        "messages": [{"role": "user", "content": "hi"}],
        "max_tokens": 100,
    })
    body = r.json()
    assert body["type"] == "message"
    assert body["role"] == "assistant"
    assert body["content"] == [{"type": "text", "text": "Hello, world."}]
    assert body["stop_reason"] == "end_turn"
    assert body["usage"] == {"input_tokens": 7, "output_tokens": 4, "cached_tokens": 0}

    assert llm.last_messages is not None
    assert llm.last_messages[0] == {"role": "system", "content": "be brief"}
    assert log[0]["api"] == "anthropic"

def test_anthropic_non_streaming_tool_call() -> None:
    llm = _FakeLLM(with_tool_call=True)
    client = TestClient(create_proxy_app(llm))

    r = client.post("/v1/messages", json={
        "model": "claude-fake",
        "messages": [{"role": "user", "content": "add 2+3"}],
        "tools": [{
            "name": "add",
            "description": "Add two numbers",
            "input_schema": {"type": "object", "properties": {"a": {"type": "number"}}},
        }],
        "max_tokens": 100,
    })
    body = r.json()
    assert body["stop_reason"] == "tool_use"
    tool_use = next(b for b in body["content"] if b["type"] == "tool_use")
    assert tool_use["name"] == "add"
    assert tool_use["input"] == {"a": 2, "b": 3}

    assert llm.last_tools is not None
    assert llm.last_tools[0]["type"] == "function"
    assert llm.last_tools[0]["function"]["name"] == "add"

def _parse_sse_anthropic(text: str) -> list[tuple[str, dict]]:
    out: list[tuple[str, dict]] = []
    for raw in text.split("\n\n"):
        event_name: str | None = None
        data: dict | None = None
        for line in raw.splitlines():
            if line.startswith("event: "):
                event_name = line[len("event: "):]
            elif line.startswith("data: "):
                data = json.loads(line[len("data: "):])
        if event_name and data is not None:
            out.append((event_name, data))
    return out

def test_anthropic_streaming_text() -> None:
    llm = _FakeLLM()
    client = TestClient(create_proxy_app(llm))

    with client.stream("POST", "/v1/messages", json={
        "model": "claude-fake",
        "messages": [{"role": "user", "content": "hi"}],
        "max_tokens": 100,
        "stream": True,
    }) as r:
        body = "".join(r.iter_text())

    events = _parse_sse_anthropic(body)
    names = [e[0] for e in events]
    assert names[0] == "message_start"
    assert names[-1] == "message_stop"
    assert "content_block_start" in names
    assert "content_block_delta" in names
    assert "content_block_stop" in names
    assert "message_delta" in names

    text = "".join(
        d["delta"]["text"]
        for n, d in events
        if n == "content_block_delta" and d.get("delta", {}).get("type") == "text_delta"
    )
    assert text == "Hello, world."

    msg_delta = next(d for n, d in events if n == "message_delta")
    assert msg_delta["delta"]["stop_reason"] == "end_turn"
    assert msg_delta["usage"] == {"input_tokens": 7, "output_tokens": 4, "cached_tokens": 0}

def test_anthropic_streaming_tool_call() -> None:
    llm = _FakeLLM(with_tool_call=True)
    client = TestClient(create_proxy_app(llm))

    with client.stream("POST", "/v1/messages", json={
        "model": "claude-fake",
        "messages": [{"role": "user", "content": "add"}],
        "max_tokens": 100,
        "stream": True,
    }) as r:
        body = "".join(r.iter_text())

    events = _parse_sse_anthropic(body)
    tool_start = next(
        d for n, d in events
        if n == "content_block_start" and d["content_block"]["type"] == "tool_use"
    )
    assert tool_start["content_block"]["name"] == "add"
    assert tool_start["content_block"]["id"] == "call-1"

    args = "".join(
        d["delta"]["partial_json"]
        for n, d in events
        if n == "content_block_delta" and d.get("delta", {}).get("type") == "input_json_delta"
    )
    assert args == '{"a":2,"b":3}'

    msg_delta = next(d for n, d in events if n == "message_delta")
    assert msg_delta["delta"]["stop_reason"] == "tool_use"

def test_anthropic_tool_result_translates() -> None:
    llm = _FakeLLM()
    client = TestClient(create_proxy_app(llm))

    client.post("/v1/messages", json={
        "model": "claude-fake",
        "messages": [
            {"role": "user", "content": "do it"},
            {"role": "assistant", "content": [
                {"type": "tool_use", "id": "tu1", "name": "add", "input": {"a": 1, "b": 2}},
            ]},
            {"role": "user", "content": [
                {"type": "tool_result", "tool_use_id": "tu1", "content": "3"},
            ]},
        ],
        "max_tokens": 50,
    })

    msgs = llm.last_messages
    assert msgs is not None

    asst = next(m for m in msgs if m["role"] == "assistant")
    assert asst["tool_calls"][0]["id"] == "tu1"
    assert asst["tool_calls"][0]["function"]["name"] == "add"
    tool_msg = next(m for m in msgs if m["role"] == "tool")
    assert tool_msg["tool_call_id"] == "tu1"
    assert tool_msg["content"] == "3"

def test_healthz() -> None:
    client = TestClient(create_proxy_app(_FakeLLM()))
    r = client.get("/healthz")
    assert r.status_code == 200
    assert r.json() == {"ok": True}
