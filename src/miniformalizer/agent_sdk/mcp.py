from __future__ import annotations

import asyncio
import time
from collections.abc import Callable
from contextlib import AsyncExitStack
from typing import Any, Sequence

from loguru import logger

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

from .tool import Tool

ArgTransform = Callable[[dict[str, Any]], dict[str, Any]]

def _content_to_text(blocks: list[Any]) -> str:

    parts: list[str] = []
    for b in blocks:
        text = getattr(b, "text", None)
        if text is not None:
            parts.append(text)
            continue

        parts.append(str(b))
    return "\n".join(parts)

class MCPToolset:


    def __init__(
        self,
        *,
        command: str,
        args: Sequence[str] = (),
        env: dict[str, str] | None = None,
        timeout: float = 120.0,
        call_timeout: float | None = None,
        tool_filter: Sequence[str] | None = None,
        arg_transforms: dict[str, ArgTransform] | None = None,
    ) -> None:
        self._params = StdioServerParameters(
            command=command, args=list(args), env=env
        )
        self._timeout = timeout
        self._call_timeout = call_timeout
        self._tool_filter = set(tool_filter) if tool_filter is not None else None
        self._arg_transforms = arg_transforms or {}
        self._stack: AsyncExitStack | None = None
        self._session: ClientSession | None = None
        self._tools: list[Tool] | None = None
        self._lock = asyncio.Lock()

    async def _ensure_session(self) -> ClientSession:
        async with self._lock:
            if self._session is not None:
                return self._session
            stack = AsyncExitStack()
            started = time.monotonic()
            try:
                read, write = await stack.enter_async_context(
                    stdio_client(self._params)
                )
                session = await stack.enter_async_context(
                    ClientSession(read, write)
                )
                await asyncio.wait_for(session.initialize(), timeout=self._timeout)
            except BaseException as exc:
                elapsed = time.monotonic() - started
                logger.error(
                    "MCP session init failed | cmd={} args={} elapsed={:.1f}s timeout={}s {}: {}",
                    self._params.command, self._params.args, elapsed,
                    self._timeout, type(exc).__name__, exc,
                )
                await stack.aclose()
                raise
            self._stack = stack
            self._session = session
            logger.info(
                "MCP session opened | cmd={} args={}",
                self._params.command, self._params.args,
            )
            return session

    async def list_tools(self) -> list[Tool]:
        if self._tools is not None:
            return self._tools
        session = await self._ensure_session()
        resp = await session.list_tools()
        tools = resp.tools
        if self._tool_filter is not None:
            tools = [t for t in tools if t.name in self._tool_filter]
        self._tools = [self._wrap(t) for t in tools]
        return self._tools

    def _wrap(self, mcp_tool: Any) -> Tool:
        name = mcp_tool.name
        description = (mcp_tool.description or name).strip().split("\n\n")[0]
        input_schema = mcp_tool.inputSchema or {
            "type": "object", "properties": {}
        }
        transform = self._arg_transforms.get(name)

        call_timeout = self._call_timeout

        async def _invoke(**kwargs: Any) -> str:
            session = await self._ensure_session()
            call_kwargs = transform(kwargs) if transform is not None else kwargs
            coro = session.call_tool(name, call_kwargs)
            if call_timeout is not None:
                try:
                    result = await asyncio.wait_for(coro, timeout=call_timeout)
                except asyncio.TimeoutError:
                    logger.warning(
                        "MCP tool call timed out | name={} timeout={}s",
                        name, call_timeout,
                    )
                    raise
            else:
                result = await coro
            text = _content_to_text(result.content)
            if result.isError:
                raise RuntimeError(text or f"MCP tool {name!r} returned error")
            return text

        _invoke.__name__ = name
        _invoke.__doc__ = description

        return Tool(
            name=name,
            description=description,
            fn=_invoke,
            schema={
                "type": "function",
                "function": {
                    "name": name,
                    "description": description,
                    "parameters": input_schema,
                },
            },
            _injects_context=False,
        )

    async def aclose(self) -> None:
        async with self._lock:
            if self._stack is not None:
                try:
                    await self._stack.aclose()
                except BaseException as exc:
                    logger.debug(
                        "MCP session cleanup failed | cmd={} {}: {}",
                        self._params.command, type(exc).__name__, exc,
                    )
            self._stack = None
            self._session = None
            self._tools = None
