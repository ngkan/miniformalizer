from __future__ import annotations

import abc
import typing as t
from dataclasses import dataclass

from loguru import logger

from .events import (
    LlmChunk,
    ReasoningDeltaChunk,
    StopChunk,
    TextDeltaChunk,
    ToolCallDeltaChunk,
    UsageChunk,
)

def _reasoning_tokens(usage: t.Any) -> int:

    d = getattr(usage, "completion_tokens_details", None)
    if d is None:
        return 0
    if isinstance(d, dict):
        return d.get("reasoning_tokens", 0) or 0
    return getattr(d, "reasoning_tokens", 0) or 0

def _cached_tokens(usage: t.Any) -> int:

    d = getattr(usage, "prompt_tokens_details", None)
    if d is None:
        return 0
    if isinstance(d, dict):
        return d.get("cached_tokens", 0) or 0
    return getattr(d, "cached_tokens", 0) or 0

@dataclass
class LLMResponse:


    message: dict
    usage: UsageChunk

class LLMBackend(abc.ABC):


    @property
    def model(self) -> str | None:

        return None

    @abc.abstractmethod
    async def complete(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs: t.Any,
    ) -> LLMResponse: ...

    async def stream(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs: t.Any,
    ) -> t.AsyncIterator[LlmChunk]:
        resp = await self.complete(messages, tools=tools, **kwargs)
        msg = resp.message
        if text := (msg.get("content") or ""):
            yield TextDeltaChunk(text=text)
        tool_calls = msg.get("tool_calls") or []
        for i, tc in enumerate(tool_calls):
            fn = tc.get("function", {})
            yield ToolCallDeltaChunk(
                index=i,
                call_id=tc.get("id"),
                name=fn.get("name"),
                arguments=fn.get("arguments") or "",
            )
        yield resp.usage
        yield StopChunk(reason="tool_calls" if tool_calls else "stop")

class LlmClientAdapter(LLMBackend):


    def __init__(self, client: t.Any, *, use_non_streamming: bool = False) -> None:
        self._client: t.Any = client
        self._use_non_streamming = use_non_streamming

    @property
    def model(self) -> str | None:
        return getattr(self._client, "model", None)

    async def _stream_via_complete(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
    ) -> t.AsyncIterator[LlmChunk]:
        import asyncio
        import sys

        frames = ["[generating.  ]", "[generating.. ]", "[generating...]"]

        last_role = messages[-1].get("role") if messages else None
        animate = (last_role == "user") and sys.stderr.isatty()
        stop_event = asyncio.Event()

        async def _animate() -> None:
            i = 0
            while not stop_event.is_set():
                sys.stderr.write(f"\033[2K\r{frames[i % len(frames)]}")
                sys.stderr.flush()
                i += 1
                try:
                    await asyncio.wait_for(stop_event.wait(), timeout=0.4)
                except asyncio.TimeoutError:
                    pass

        anim_task = asyncio.create_task(_animate()) if animate else None
        try:
            resp = await self._client.acomplete_query(messages, tools=tools)
        finally:
            if anim_task is not None:
                stop_event.set()
                await anim_task
                sys.stderr.write("\033[2K\r")
                sys.stderr.flush()
        if not resp.choices:
            raise ValueError(f"API returned no choices (finish_reason may indicate a content filter or error)")
        msg = resp.choices[0].message
        finish = resp.choices[0].finish_reason

        reasoning = (
            getattr(msg, "reasoning_content", None)
            or (getattr(msg, "model_extra", {}) or {}).get("reasoning_content")
            or getattr(msg, "reasoning", None)
        )
        logger.debug(
            "acomplete_query response: finish={!r} content_len={} reasoning_len={} tool_calls={}",
            finish,
            len(msg.content) if msg.content else 0,
            len(reasoning) if reasoning else 0,
            len(msg.tool_calls) if msg.tool_calls else 0,
        )
        if reasoning:
            yield ReasoningDeltaChunk(text=reasoning)

        if msg.content:
            yield TextDeltaChunk(text=msg.content)

        for i, tc in enumerate(msg.tool_calls or []):
            fn = tc.function
            yield ToolCallDeltaChunk(
                index=i,
                call_id=tc.id,
                name=fn.name,
                arguments=fn.arguments or "",
            )

        usage = resp.usage
        yield UsageChunk(
            prompt_tokens=getattr(usage, "prompt_tokens", 0) or 0,
            completion_tokens=getattr(usage, "completion_tokens", 0) or 0,
            reasoning_tokens=_reasoning_tokens(usage),
            cached_tokens=_cached_tokens(usage),
        )
        yield StopChunk(reason=finish or ("tool_calls" if msg.tool_calls else "stop"))

    async def stream(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs: t.Any,
    ) -> t.AsyncIterator[LlmChunk]:
        if self._use_non_streamming:
            async for chunk in self._stream_via_complete(messages, tools=tools):
                yield chunk
            return

        prompt_tokens = 0
        completion_tokens = 0
        reasoning_tokens = 0
        cached_tokens = 0
        finish_reason: str | None = None
        seen_tool_call = False
        content_len = 0
        tool_call_indices: set[int] = set()

        async for event in self._client.astream_query(messages, tools=tools):
            if usage := getattr(event, "usage", None):
                prompt_tokens = getattr(usage, "prompt_tokens", 0) or 0
                completion_tokens = getattr(usage, "completion_tokens", 0) or 0
                reasoning_tokens = _reasoning_tokens(usage)
                cached_tokens = _cached_tokens(usage)

            choices = getattr(event, "choices", None) or []
            if not choices:
                continue
            choice = choices[0]
            if reason := getattr(choice, "finish_reason", None):
                finish_reason = reason

            delta = getattr(choice, "delta", None)
            if delta is None:
                continue

            if reasoning := (
                getattr(delta, "reasoning", None)
                or getattr(delta, "reasoning_content", None)
            ):
                yield ReasoningDeltaChunk(text=reasoning)

            if text := getattr(delta, "content", None):
                content_len += len(text)
                yield TextDeltaChunk(text=text)

            for tc in getattr(delta, "tool_calls", None) or []:
                seen_tool_call = True
                tool_call_indices.add(getattr(tc, "index", 0) or 0)
                fn = getattr(tc, "function", None)
                yield ToolCallDeltaChunk(
                    index=getattr(tc, "index", 0) or 0,
                    call_id=getattr(tc, "id", None),
                    name=getattr(fn, "name", None) if fn else None,
                    arguments=(getattr(fn, "arguments", "") if fn else "") or "",
                )

        logger.debug(
            "astream_query response: finish={!r} content_len={} tool_calls={}",
            finish_reason, content_len, len(tool_call_indices),
        )
        yield UsageChunk(
            prompt_tokens=prompt_tokens,
            completion_tokens=completion_tokens,
            reasoning_tokens=reasoning_tokens,
            cached_tokens=cached_tokens,
        )
        yield StopChunk(
            reason=finish_reason or ("tool_calls" if seen_tool_call else "stop")
        )

    async def complete(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs: t.Any,
    ) -> LLMResponse:
        text_parts: list[str] = []
        tc_acc: dict[int, dict] = {}
        usage = UsageChunk()

        async for chunk in self.stream(messages, tools=tools, **kwargs):
            if isinstance(chunk, TextDeltaChunk):
                text_parts.append(chunk.text)
            elif isinstance(chunk, ToolCallDeltaChunk):
                slot = tc_acc.setdefault(
                    chunk.index, {"id": None, "name": None, "arguments": ""}
                )
                if chunk.call_id is not None:
                    slot["id"] = chunk.call_id
                if chunk.name is not None:
                    slot["name"] = chunk.name
                slot["arguments"] += chunk.arguments
            elif isinstance(chunk, UsageChunk):
                usage = chunk

        msg: dict = {"role": "assistant", "content": "".join(text_parts) or None}
        if tc_acc:
            msg["tool_calls"] = [
                {
                    "id": v["id"],
                    "type": "function",
                    "function": {"name": v["name"], "arguments": v["arguments"]},
                }
                for _, v in sorted(tc_acc.items())
            ]
        return LLMResponse(message=msg, usage=usage)

class LoadBalancedBackend(LLMBackend):


    def __init__(self, backends: list["LLMBackend"]) -> None:
        if not backends:
            raise ValueError("LoadBalancedBackend requires at least one backend")
        self._backends = backends
        self._active = [0] * len(backends)
        self._dispatched = [0] * len(backends)
        self._tiebreak = 0

    def _pick(self) -> int:
        m = min(self._active)
        candidates = [i for i, a in enumerate(self._active) if a == m]
        idx = candidates[self._tiebreak % len(candidates)]
        self._tiebreak += 1
        return idx

    def stats(self) -> list[tuple[int, int]]:

        return list(zip(self._active, self._dispatched))

    @property
    def model(self) -> str | None:
        return self._backends[0].model

    async def stream(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs: t.Any,
    ) -> t.AsyncIterator[LlmChunk]:
        i = self._pick()
        self._active[i] += 1
        self._dispatched[i] += 1
        try:
            async for chunk in self._backends[i].stream(messages, tools=tools, **kwargs):
                yield chunk
        finally:
            self._active[i] -= 1

    async def complete(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs: t.Any,
    ) -> LLMResponse:
        i = self._pick()
        self._active[i] += 1
        self._dispatched[i] += 1
        try:
            return await self._backends[i].complete(messages, tools=tools, **kwargs)
        finally:
            self._active[i] -= 1
