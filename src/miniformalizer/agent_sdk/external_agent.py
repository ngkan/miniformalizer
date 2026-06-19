from __future__ import annotations

import asyncio
import json
import os
import typing as t
import urllib.error
import urllib.request

from loguru import logger

from .agent import BaseAgent, ObserverParam, _session_from_kwargs
from .events import (
    AgentEvent,
    AssistantMessage,
    Final,
    IterationStart,
    ToolCall,
    ToolResult,
    Usage,
)
from .session import Session

class ExternalAgentParser:


    async def parse(
        self, lines: t.AsyncIterator[str], *, author: str
    ) -> t.AsyncIterator[AgentEvent]:
        raise NotImplementedError
        yield

class ExternalAgent(BaseAgent):


    def __init__(
        self,
        *,
        name: str,
        command: list[str],
        parser: ExternalAgentParser,
        working_dir: str | None = None,
        env: dict[str, str] | None = None,
        observer: ObserverParam = None,
    ) -> None:
        super().__init__()
        if observer is not None:
            self.observer = observer
        self.name = name
        self.command = command
        self.parser = parser
        self.working_dir = working_dir
        self.env = env
        self._process: asyncio.subprocess.Process | None = None

    async def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:


        if session is None:
            session = _session_from_kwargs(session_kwargs)
        full_cmd = [*self.command, prompt]

        proc_env: dict[str, str] | None = None
        if self.env:
            proc_env = dict(os.environ)
            proc_env.update(self.env)

        self._process = await asyncio.create_subprocess_exec(
            *full_cmd,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.DEVNULL,
            cwd=self.working_dir,
            env=proc_env,
        )

        try:
            async for event in self.parser.parse(self._read_lines(), author=self.name):
                yield event
                await self._notify_observer(event, session)
        finally:
            await self._drain()

    async def stream(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:

        async for event in self.run(
            prompt, session_kwargs=session_kwargs, session=session
        ):
            yield event

    async def _read_lines(self) -> t.AsyncIterator[str]:
        if self._process is None or self._process.stdout is None:
            return
        while True:
            line = await self._process.stdout.readline()
            if not line:
                break
            decoded = line.decode("utf-8", errors="replace").rstrip("\n")
            if decoded:
                yield decoded

    async def _drain(self) -> None:

        if self._process is None:
            return
        p = self._process
        try:
            if p.returncode is None:
                p.terminate()
                try:
                    await asyncio.wait_for(p.wait(), timeout=5.0)
                except asyncio.TimeoutError:
                    logger.warning(
                        "graceful terminate timed out — forcing kill | pid={}",
                        p.pid,
                    )
                    p.kill()
                    await p.wait()
        except ProcessLookupError:
            pass

    async def aclose(self) -> None:

        if self._process is not None and self._process.returncode is None:
            try:
                self._process.terminate()
                try:
                    await asyncio.wait_for(self._process.wait(), timeout=5.0)
                except asyncio.TimeoutError:
                    logger.warning(
                        "graceful terminate timed out — forcing kill | pid={}",
                        self._process.pid,
                    )
                    self._process.kill()
                    await self._process.wait()
            except ProcessLookupError:
                pass
            self._process = None

class ClaudeCodeParser(ExternalAgentParser):


    def __init__(self) -> None:
        self._tool_names: dict[str, str] = {}
        self._iteration = 0

    async def parse(
        self, lines: t.AsyncIterator[str], *, author: str
    ) -> t.AsyncIterator[AgentEvent]:
        final_text = ""

        async for raw in lines:
            try:
                event = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if not isinstance(event, dict):
                continue

            typ = event.get("type", "")

            if typ == "system":
                continue

            elif typ == "assistant":
                self._iteration += 1
                yield IterationStart(author=author, iteration=self._iteration)

                msg = event.get("message", {})
                content_blocks: list = msg.get("content", [])
                text_parts: list[str] = []
                tc_events: list[ToolCall] = []

                for block in content_blocks:
                    if not isinstance(block, dict):
                        continue
                    bt = block.get("type", "")
                    if bt == "text":
                        text_parts.append(block.get("text", ""))
                    elif bt == "tool_use":
                        tc = ToolCall(
                            author=author,
                            call_id=block.get("id", ""),
                            name=block.get("name", ""),
                            arguments=block.get("input", {}),
                        )
                        tc_events.append(tc)
                        self._tool_names[tc.call_id] = tc.name
                    elif bt == "thinking":
                        text_parts.append(block.get("thinking", ""))
                    elif bt == "redacted_thinking":
                        text_parts.append(block.get("data", ""))

                yield AssistantMessage(
                    author=author,
                    text="".join(text_parts),
                    tool_calls=tc_events,
                )

                usage = msg.get("usage", {})
                if usage.get("input_tokens") or usage.get("output_tokens"):
                    yield Usage(
                        author=author,
                        prompt_tokens=usage.get("input_tokens", 0) or 0,
                        completion_tokens=usage.get("output_tokens", 0) or 0,
                        cached_tokens=0,
                        model=msg.get("model"),
                    )

                for tc in tc_events:
                    yield tc

                if not tc_events and text_parts:
                    final_text = "".join(text_parts)

            elif typ == "user":
                for block in event.get("message", {}).get("content", []):
                    if not isinstance(block, dict):
                        continue
                    if block.get("type") == "tool_result":
                        content = block.get("content", "")
                        if isinstance(content, list):
                            content = _flatten_content(content)
                        yield ToolResult(
                            author=author,
                            call_id=block.get("tool_use_id", ""),
                            name=self._tool_names.get(
                                block.get("tool_use_id", ""), ""
                            ),
                            response=content,
                            is_error=bool(block.get("is_error", False)),
                        )

            elif typ == "result":
                result_text = event.get("result", "")
                if result_text:
                    final_text = result_text

        yield Final(author=author, text=final_text)

class CodexParser(ExternalAgentParser):


    def __init__(self) -> None:
        self._tool_names: dict[str, str] = {}
        self._iteration = 0

    async def parse(
        self, lines: t.AsyncIterator[str], *, author: str
    ) -> t.AsyncIterator[AgentEvent]:
        final_text = ""
        step_text: list[str] = []
        step_tools: list[ToolCall] = []
        done = False

        async for raw in lines:
            if done:
                break
            try:
                event = json.loads(raw)
            except json.JSONDecodeError:
                continue
            if not isinstance(event, dict):
                continue

            typ = event.get("type", "")

            if typ == "thread.started":
                continue

            elif typ == "turn.started":
                self._iteration += 1
                step_text = []
                step_tools = []
                yield IterationStart(author=author, iteration=self._iteration)

            elif typ == "item.completed":
                item: dict = event.get("item", {})
                if not isinstance(item, dict):
                    continue
                item_type: str = item.get("type", "")

                if item_type == "message" and item.get("role") == "assistant":
                    content = item.get("content", "")
                    if isinstance(content, list):
                        content = _flatten_content(content)
                    elif isinstance(content, str):
                        pass
                    else:
                        content = str(content)
                    if content:
                        step_text.append(str(content))

                elif item_type == "reasoning":
                    content = item.get("content", "")
                    if isinstance(content, list):
                        content = _flatten_content(content)
                    if content:
                        step_text.append(str(content))

                elif item_type == "function_call":
                    call_id = item.get("call_id", "")
                    name = item.get("name", "")
                    raw_args = item.get("arguments", "{}")
                    args = _safe_decode_args(raw_args)
                    self._tool_names[call_id] = name
                    tc = ToolCall(
                        author=author,
                        call_id=call_id,
                        name=name,
                        arguments=args,
                    )
                    step_tools.append(tc)
                    yield tc

                elif item_type == "function_call_output":
                    call_id = item.get("call_id", "")
                    output = item.get("output", "")
                    if isinstance(output, list):
                        output = _flatten_content(output)
                    yield ToolResult(
                        author=author,
                        call_id=call_id,
                        name=self._tool_names.get(call_id, ""),
                        response=str(output),
                    )

            elif typ == "turn.completed":
                text = "".join(step_text)
                yield AssistantMessage(
                    author=author,
                    text=text,
                    tool_calls=list(step_tools),
                )

                usage: dict = event.get("usage", {})
                if usage.get("input_tokens") or usage.get("output_tokens"):
                    yield Usage(
                        author=author,
                        prompt_tokens=usage.get("input_tokens", 0) or 0,
                        completion_tokens=usage.get("output_tokens", 0) or 0,
                        cached_tokens=0,
                        model=event.get("model"),
                    )

                if not step_tools and text:
                    final_text = text

            elif typ == "turn.failed":
                error_info = event.get("error", {})
                msg = (
                    error_info.get("message", "")
                    if isinstance(error_info, dict)
                    else str(error_info)
                )
                done = True
                if not final_text:
                    final_text = msg or "(codex turn failed)"

            elif typ == "error":
                message = event.get("message", "")
                if message:
                    step_text.append(f"[codex error: {message}]")

        yield Final(author=author, text=final_text)

_CONTENT_TEXT_TYPES: set[str] = {
    "text",
    "output_text",
    "input_text",
    "reasoning_text",
}

def _flatten_content(blocks: list[t.Any]) -> str:

    parts: list[str] = []
    for b in blocks:
        if isinstance(b, dict) and b.get("type") in _CONTENT_TEXT_TYPES:
            parts.append(b.get("text", ""))
        else:
            parts.append(str(b))
    return "".join(parts)

def _safe_decode_args(raw: str | dict) -> dict:

    if isinstance(raw, dict):
        return raw
    try:
        return json.loads(raw or "{}")
    except json.JSONDecodeError:
        return {"_raw": raw}

_JSON_HEADERS: dict[str, str] = {
    "Content-Type": "application/json",
    "Accept": "application/json",
}
_JSON_METHODS: set[str] = {"POST", "PUT", "PATCH", "DELETE"}

async def _http_json(
    method: str, url: str, body: dict | None = None, *, timeout: int = 120
) -> dict:


    def _do() -> dict:
        data = json.dumps(body).encode() if body is not None else None
        req = urllib.request.Request(
            url,
            data=data,
            method=method,
            headers=_JSON_HEADERS,
        )
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read().decode("utf-8")
                return json.loads(raw) if raw else {}
        except urllib.error.HTTPError as e:
            detail = ""
            try:
                detail = e.read().decode("utf-8", errors="replace")[:500]
            except Exception:
                pass
            raise RuntimeError(
                f"HTTP {e.code} {e.reason}: {detail}"
            ) from e

    return await asyncio.to_thread(_do)

class OpenCodeParser(ExternalAgentParser):


    def __init__(self) -> None:
        self._step = 0
        self._step_text: list[str] = []
        self._step_tools: list[ToolCall] = []

    async def parse(
        self, lines: t.AsyncIterator[str], *, author: str
    ) -> t.AsyncIterator[AgentEvent]:


        async def _aiter() -> t.AsyncIterator[dict]:
            async for raw in lines:
                try:
                    part = json.loads(raw)
                except json.JSONDecodeError:
                    continue
                if isinstance(part, dict):
                    yield part

        async for event in self._parse_async(_aiter(), author=author):
            yield event

    async def parse_parts(
        self, parts: list[dict], *, author: str
    ) -> t.AsyncIterator[AgentEvent]:


        async def _aiter() -> t.AsyncIterator[dict]:
            for part in parts:
                if isinstance(part, dict):
                    yield part

        async for event in self._parse_async(_aiter(), author=author):
            yield event

    async def _parse_async(
        self, parts: t.AsyncIterator[dict], *, author: str
    ) -> t.AsyncIterator[AgentEvent]:
        final_text = ""
        emitted_final = False

        async for part in parts:
            typ = part.get("type", "")

            if typ == "step-start":
                self._step += 1
                self._step_text = []
                self._step_tools = []
                yield IterationStart(author=author, iteration=self._step)

            elif typ in ("reasoning", "text"):
                text: str = part.get("text", "")
                if text:
                    self._step_text.append(text)

            elif typ == "tool":
                call_id: str = part.get("callID", "")
                tool_name: str = part.get("tool", "")
                state: dict = part.get("state", {})
                status: str = state.get("status", "")
                args: dict = state.get("input", {})

                if status in ("pending", "running"):
                    tc = ToolCall(
                        author=author,
                        call_id=call_id,
                        name=tool_name,
                        arguments=args,
                    )
                    self._step_tools.append(tc)
                    yield tc
                elif status == "completed":
                    yield ToolResult(
                        author=author,
                        call_id=call_id,
                        name=tool_name,
                        response=state.get("output", ""),
                    )
                elif status == "error":
                    yield ToolResult(
                        author=author,
                        call_id=call_id,
                        name=tool_name,
                        response=state.get("error", ""),
                        is_error=True,
                    )

            elif typ == "step-finish":
                text = "".join(self._step_text)
                tools = list(self._step_tools)
                yield AssistantMessage(
                    author=author, text=text, tool_calls=tools
                )

                tokens: dict = part.get("tokens", {})
                if tokens.get("input") or tokens.get("output"):
                    yield Usage(
                        author=author,
                        prompt_tokens=tokens.get("input", 0) or 0,
                        completion_tokens=tokens.get("output", 0) or 0,
                        cached_tokens=0,
                        model=part.get("modelID") or part.get("model"),
                    )

                if not tools and text:
                    final_text = text
                    emitted_final = True
                    yield Final(author=author, text=text)

        if not emitted_final:
            fallback = final_text or "".join(self._step_text)
            yield Final(author=author, text=fallback)

class OpenCodeAgent(BaseAgent):


    def __init__(
        self,
        *,
        name: str,
        base_url: str = "http://127.0.0.1:4096",
        spawn: bool = False,
        port: int = 4096,
        working_dir: str | None = None,
        opencode_cmd: str = "opencode",
        observer: ObserverParam = None,
    ) -> None:
        super().__init__()
        if observer is not None:
            self.observer = observer
        self.name = name
        self.base_url = base_url
        self._spawn = spawn
        self._port = port
        self.working_dir = working_dir
        self._opencode_cmd = opencode_cmd
        self._process: asyncio.subprocess.Process | None = None
        self._parser = OpenCodeParser()

    async def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:

        if session is None:
            session = _session_from_kwargs(session_kwargs)

        ev = IterationStart(author=self.name, iteration=1)
        yield ev
        await self._notify_observer(ev, session)
        await self._ensure_server()

        resp = await _http_json(
            "POST", f"{self.base_url}/session", {"title": self.name}
        )
        session_id: str = resp["id"]

        try:

            resp = await _http_json(
                "POST",
                f"{self.base_url}/session/{session_id}/message",
                {"parts": [{"type": "text", "text": prompt}]},
            )
            parts: list[dict] = resp.get("parts", [])

            async for event in self._parser.parse_parts(parts, author=self.name):
                yield event
                await self._notify_observer(event, session)
        finally:

            try:
                await _http_json(
                    "DELETE", f"{self.base_url}/session/{session_id}"
                )
            except Exception:
                pass

    async def stream(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:

        async for event in self.run(
            prompt, session_kwargs=session_kwargs, session=session
        ):
            yield event

    async def _ensure_server(self) -> None:
        if not self._spawn:
            return
        if self._process is not None and self._process.returncode is not None:
            self._process = None
        if self._process is not None:
            return

        proc_env: dict[str, str] | None = None
        cmd = [self._opencode_cmd, "serve", "--port", str(self._port)]

        self._process = await asyncio.create_subprocess_exec(
            *cmd,
            stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.DEVNULL,
            cwd=self.working_dir,
            env=proc_env,
        )

        last_exc: Exception | None = None
        for attempt in range(60):
            try:
                await _http_json(
                    "GET",
                    f"{self.base_url}/global/health",
                    timeout=5,
                )
                logger.info(
                    "opencode server healthy | port={} attempt={}",
                    self._port, attempt + 1,
                )
                return
            except Exception as exc:
                last_exc = exc
                logger.debug(
                    "opencode health check failed | port={} attempt={}/60 {}: {}",
                    self._port, attempt + 1, type(exc).__name__, exc,
                )
                await asyncio.sleep(0.5)

        logger.error(
            "opencode serve did not become healthy within 30 s | port={} last_exc={}: {}",
            self._port,
            type(last_exc).__name__ if last_exc else None,
            last_exc,
        )
        raise RuntimeError(
            f"opencode serve did not become healthy within 30 s (last error: {last_exc})"
        )

    async def aclose(self) -> None:

        if self._process is not None and self._process.returncode is None:
            try:
                self._process.terminate()
                try:
                    await asyncio.wait_for(
                        self._process.wait(), timeout=5.0
                    )
                except asyncio.TimeoutError:
                    logger.warning(
                        "opencode graceful terminate timed out — forcing kill | pid={}",
                        self._process.pid,
                    )
                    self._process.kill()
                    await self._process.wait()
            except ProcessLookupError:
                pass
            self._process = None
