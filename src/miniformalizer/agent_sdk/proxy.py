from __future__ import annotations

import json
import time
import typing as t
import uuid
from collections.abc import Callable

from fastapi import FastAPI, Request
from fastapi.responses import JSONResponse, StreamingResponse

from .events import StopChunk, TextDeltaChunk, ToolCallDeltaChunk, UsageChunk
from .llm import LLMBackend

RequestLog = Callable[[dict], None]

def create_proxy_app(
    llm: LLMBackend,
    *,
    request_log: RequestLog | None = None,
) -> t.Any:

    app = FastAPI(title="miniformalizer.proxy")

    @app.post("/v1/chat/completions")
    async def openai_chat_completions(request: Request) -> t.Any:
        body = await request.json()
        return await _handle_openai(llm, body, request_log)

    @app.post("/v1/messages")
    async def anthropic_messages(request: Request) -> t.Any:
        body = await request.json()
        return await _handle_anthropic(llm, body, request_log)

    @app.get("/healthz")
    async def healthz() -> dict:
        return {"ok": True}

    return app

def run_proxy(
    llm: LLMBackend,
    *,
    host: str = "127.0.0.1",
    port: int = 8765,
    request_log: RequestLog | None = None,
) -> None:

    import uvicorn

    app = create_proxy_app(llm, request_log=request_log)
    uvicorn.run(app, host=host, port=port, log_level="warning")

async def _handle_openai(
    llm: LLMBackend,
    body: dict,
    request_log: RequestLog | None,
) -> t.Any:
    messages: list[dict] = body.get("messages") or []
    tools: list[dict] | None = body.get("tools")
    model: str = body.get("model", "")
    stream: bool = bool(body.get("stream", False))
    kwargs = _kwargs_from_openai(body)
    started = time.monotonic()
    completion_id = f"chatcmpl-{uuid.uuid4().hex}"

    if stream:
        async def gen() -> t.AsyncIterator[str]:
            text_parts: list[str] = []
            usage = UsageChunk()
            finish_reason = "stop"
            seen_tool_call_chunk = False
            first = True
            async for chunk in llm.stream(messages, tools=tools, **kwargs):
                if isinstance(chunk, TextDeltaChunk):
                    delta: dict = {"content": chunk.text}
                    if first:
                        delta["role"] = "assistant"
                        first = False
                    text_parts.append(chunk.text)
                    yield _sse_openai_chunk(completion_id, model, delta=delta)
                elif isinstance(chunk, ToolCallDeltaChunk):
                    seen_tool_call_chunk = True
                    delta = {
                        "tool_calls": [
                            {
                                "index": chunk.index,
                                "id": chunk.call_id,
                                "type": "function",
                                "function": {
                                    "name": chunk.name,
                                    "arguments": chunk.arguments,
                                },
                            }
                        ]
                    }
                    if first:
                        delta["role"] = "assistant"
                        first = False
                    yield _sse_openai_chunk(completion_id, model, delta=delta)
                elif isinstance(chunk, UsageChunk):
                    usage = chunk
                elif isinstance(chunk, StopChunk):
                    finish_reason = chunk.reason or (
                        "tool_calls" if seen_tool_call_chunk else "stop"
                    )

            yield _sse_openai_chunk(
                completion_id, model, delta={}, finish_reason=finish_reason,
                usage=usage,
            )
            yield "data: [DONE]\n\n"

            if request_log:
                request_log(_record(
                    api="openai", model=model, stream=True,
                    messages=messages, tools=tools,
                    response_text="".join(text_parts), usage=usage,
                    elapsed_ms=int((time.monotonic() - started) * 1000),
                ))

        return StreamingResponse(gen(), media_type="text/event-stream")

    resp = await llm.complete(messages, tools=tools, **kwargs)
    msg = resp.message
    finish_reason = "tool_calls" if msg.get("tool_calls") else "stop"
    payload = {
        "id": completion_id,
        "object": "chat.completion",
        "created": int(time.time()),
        "model": model,
        "choices": [
            {
                "index": 0,
                "message": {
                    "role": "assistant",
                    "content": msg.get("content"),
                    **({"tool_calls": msg["tool_calls"]} if msg.get("tool_calls") else {}),
                },
                "finish_reason": finish_reason,
            }
        ],
        "usage": _usage_openai(resp.usage),
    }
    if request_log:
        request_log(_record(
            api="openai", model=model, stream=False,
            messages=messages, tools=tools,
            response_text=msg.get("content") or "", usage=resp.usage,
            elapsed_ms=int((time.monotonic() - started) * 1000),
        ))
    return JSONResponse(payload)

def _kwargs_from_openai(body: dict) -> dict:

    out: dict = {}
    for k in ("temperature", "top_p", "max_tokens", "max_completion_tokens",
              "stop", "presence_penalty", "frequency_penalty", "seed",
              "tool_choice"):
        if k in body:
            out[k] = body[k]
    return out

def _sse_openai_chunk(
    completion_id: str,
    model: str,
    *,
    delta: dict,
    finish_reason: str | None = None,
    usage: UsageChunk | None = None,
) -> str:
    payload: dict = {
        "id": completion_id,
        "object": "chat.completion.chunk",
        "created": int(time.time()),
        "model": model,
        "choices": [
            {"index": 0, "delta": delta, "finish_reason": finish_reason}
        ],
    }
    if usage is not None and finish_reason is not None:
        payload["usage"] = _usage_openai(usage)
    return f"data: {json.dumps(payload)}\n\n"

def _usage_openai(u: UsageChunk) -> dict:
    return {
        "prompt_tokens": u.prompt_tokens,
        "completion_tokens": u.completion_tokens,
        "cached_tokens": u.cached_tokens,
        "total_tokens": u.prompt_tokens + u.completion_tokens,
    }

async def _handle_anthropic(
    llm: LLMBackend,
    body: dict,
    request_log: RequestLog | None,
) -> t.Any:
    messages = _messages_anthropic_to_openai(body)
    tools = _tools_anthropic_to_openai(body.get("tools"))
    model: str = body.get("model", "")
    stream: bool = bool(body.get("stream", False))
    kwargs = _kwargs_from_anthropic(body)
    started = time.monotonic()
    msg_id = f"msg_{uuid.uuid4().hex}"

    if stream:
        async def gen() -> t.AsyncIterator[str]:
            text_parts: list[str] = []
            usage = UsageChunk()
            stop_reason = "end_turn"
            seen_tool_call = False

            yield _sse_anthropic_event("message_start", {
                "type": "message_start",
                "message": {
                    "id": msg_id,
                    "type": "message",
                    "role": "assistant",
                    "content": [],
                    "model": model,
                    "stop_reason": None,
                    "stop_sequence": None,
                    "usage": {"input_tokens": 0, "output_tokens": 0},
                },
            })

            text_block_open = False
            tool_blocks: dict[int, dict] = {}
            next_block_index = 0

            async for chunk in llm.stream(messages, tools=tools, **kwargs):
                if isinstance(chunk, TextDeltaChunk):
                    if not text_block_open:
                        yield _sse_anthropic_event("content_block_start", {
                            "type": "content_block_start",
                            "index": next_block_index,
                            "content_block": {"type": "text", "text": ""},
                        })
                        text_block_idx = next_block_index
                        next_block_index += 1
                        text_block_open = True
                    yield _sse_anthropic_event("content_block_delta", {
                        "type": "content_block_delta",
                        "index": text_block_idx,
                        "delta": {"type": "text_delta", "text": chunk.text},
                    })
                    text_parts.append(chunk.text)

                elif isinstance(chunk, ToolCallDeltaChunk):
                    seen_tool_call = True
                    if text_block_open:
                        yield _sse_anthropic_event("content_block_stop", {
                            "type": "content_block_stop",
                            "index": text_block_idx,
                        })
                        text_block_open = False

                    slot = tool_blocks.get(chunk.index)
                    if slot is None:
                        slot = {
                            "block_idx": next_block_index,
                            "id": chunk.call_id or f"toolu_{uuid.uuid4().hex}",
                            "name": chunk.name or "",
                            "args": "",
                            "started": False,
                        }
                        tool_blocks[chunk.index] = slot
                        next_block_index += 1

                    if chunk.call_id:
                        slot["id"] = chunk.call_id
                    if chunk.name:
                        slot["name"] = chunk.name

                    if not slot["started"]:
                        yield _sse_anthropic_event("content_block_start", {
                            "type": "content_block_start",
                            "index": slot["block_idx"],
                            "content_block": {
                                "type": "tool_use",
                                "id": slot["id"],
                                "name": slot["name"],
                                "input": {},
                            },
                        })
                        slot["started"] = True

                    if chunk.arguments:
                        slot["args"] += chunk.arguments
                        yield _sse_anthropic_event("content_block_delta", {
                            "type": "content_block_delta",
                            "index": slot["block_idx"],
                            "delta": {
                                "type": "input_json_delta",
                                "partial_json": chunk.arguments,
                            },
                        })

                elif isinstance(chunk, UsageChunk):
                    usage = chunk
                elif isinstance(chunk, StopChunk):
                    stop_reason = "tool_use" if seen_tool_call else "end_turn"

            if text_block_open:
                yield _sse_anthropic_event("content_block_stop", {
                    "type": "content_block_stop", "index": text_block_idx,
                })
            for slot in tool_blocks.values():
                if slot["started"]:
                    yield _sse_anthropic_event("content_block_stop", {
                        "type": "content_block_stop",
                        "index": slot["block_idx"],
                    })

            yield _sse_anthropic_event("message_delta", {
                "type": "message_delta",
                "delta": {"stop_reason": stop_reason, "stop_sequence": None},
                "usage": {
                    "input_tokens": usage.prompt_tokens,
                    "output_tokens": usage.completion_tokens,
                    "cached_tokens": usage.cached_tokens,
                },
            })
            yield _sse_anthropic_event("message_stop", {"type": "message_stop"})

            if request_log:
                request_log(_record(
                    api="anthropic", model=model, stream=True,
                    messages=messages, tools=tools,
                    response_text="".join(text_parts), usage=usage,
                    elapsed_ms=int((time.monotonic() - started) * 1000),
                ))

        return StreamingResponse(gen(), media_type="text/event-stream")

    resp = await llm.complete(messages, tools=tools, **kwargs)
    msg = resp.message
    blocks: list[dict] = []
    if text := msg.get("content"):
        blocks.append({"type": "text", "text": text})
    for tc in msg.get("tool_calls") or []:
        fn = tc.get("function", {})
        try:
            input_obj = json.loads(fn.get("arguments") or "{}")
        except json.JSONDecodeError:
            input_obj = {"_raw": fn.get("arguments", "")}
        blocks.append({
            "type": "tool_use",
            "id": tc.get("id", f"toolu_{uuid.uuid4().hex}"),
            "name": fn.get("name", ""),
            "input": input_obj,
        })

    payload = {
        "id": msg_id,
        "type": "message",
        "role": "assistant",
        "content": blocks,
        "model": model,
        "stop_reason": "tool_use" if msg.get("tool_calls") else "end_turn",
        "stop_sequence": None,
        "usage": {
            "input_tokens": resp.usage.prompt_tokens,
            "output_tokens": resp.usage.completion_tokens,
            "cached_tokens": resp.usage.cached_tokens,
        },
    }
    if request_log:
        request_log(_record(
            api="anthropic", model=model, stream=False,
            messages=messages, tools=tools,
            response_text=msg.get("content") or "", usage=resp.usage,
            elapsed_ms=int((time.monotonic() - started) * 1000),
        ))
    return JSONResponse(payload)

def _kwargs_from_anthropic(body: dict) -> dict:
    out: dict = {}
    for src, dst in (
        ("temperature", "temperature"),
        ("top_p", "top_p"),
        ("max_tokens", "max_tokens"),
        ("stop_sequences", "stop"),
    ):
        if src in body:
            out[dst] = body[src]
    return out

def _sse_anthropic_event(event_name: str, payload: dict) -> str:
    return f"event: {event_name}\ndata: {json.dumps(payload)}\n\n"

def _messages_anthropic_to_openai(body: dict) -> list[dict]:

    out: list[dict] = []
    system = body.get("system")
    if isinstance(system, str) and system:
        out.append({"role": "system", "content": system})
    elif isinstance(system, list):
        out.append({"role": "system", "content": _flatten_text_blocks(system)})

    for m in body.get("messages") or []:
        role = m.get("role", "user")
        content = m.get("content")
        if isinstance(content, str):
            out.append({"role": role, "content": content})
            continue
        if not isinstance(content, list):
            out.append({"role": role, "content": str(content)})
            continue

        if role == "assistant":
            text_parts: list[str] = []
            tool_calls: list[dict] = []
            for b in content:
                if not isinstance(b, dict):
                    continue
                if b.get("type") == "text":
                    text_parts.append(b.get("text", ""))
                elif b.get("type") == "tool_use":
                    tool_calls.append({
                        "id": b.get("id", ""),
                        "type": "function",
                        "function": {
                            "name": b.get("name", ""),
                            "arguments": json.dumps(b.get("input") or {}),
                        },
                    })
            msg: dict = {"role": "assistant", "content": "".join(text_parts) or None}
            if tool_calls:
                msg["tool_calls"] = tool_calls
            out.append(msg)
        else:

            tool_results: list[dict] = []
            text_parts = []
            for b in content:
                if not isinstance(b, dict):
                    continue
                if b.get("type") == "tool_result":
                    inner = b.get("content", "")
                    if isinstance(inner, list):
                        inner = _flatten_text_blocks(inner)
                    tool_results.append({
                        "role": "tool",
                        "tool_call_id": b.get("tool_use_id", ""),
                        "content": str(inner),
                    })
                elif b.get("type") == "text":
                    text_parts.append(b.get("text", ""))
            if text_parts:
                out.append({"role": role, "content": "".join(text_parts)})
            out.extend(tool_results)
    return out

def _tools_anthropic_to_openai(tools: list[dict] | None) -> list[dict] | None:
    if not tools:
        return None
    out: list[dict] = []
    for t_ in tools:
        if not isinstance(t_, dict):
            continue
        out.append({
            "type": "function",
            "function": {
                "name": t_.get("name", ""),
                "description": t_.get("description", ""),
                "parameters": t_.get("input_schema") or {"type": "object"},
            },
        })
    return out

def _flatten_text_blocks(blocks: list[t.Any]) -> str:
    parts: list[str] = []
    for b in blocks:
        if isinstance(b, dict) and b.get("type") == "text":
            parts.append(b.get("text", ""))
        else:
            parts.append(str(b))
    return "".join(parts)

def _record(
    *,
    api: str,
    model: str,
    stream: bool,
    messages: list[dict],
    tools: list[dict] | None,
    response_text: str,
    usage: UsageChunk,
    elapsed_ms: int,
) -> dict:
    return {
        "api": api,
        "model": model,
        "stream": stream,
        "messages": messages,
        "tools": tools,
        "response_text": response_text,
        "usage": {
            "prompt_tokens": usage.prompt_tokens,
            "completion_tokens": usage.completion_tokens,
            "cached_tokens": usage.cached_tokens,
        },
        "elapsed_ms": elapsed_ms,
        "ts": time.time(),
    }

__all__ = [
    "create_proxy_app",
    "run_proxy",
    "RequestLog",
]
