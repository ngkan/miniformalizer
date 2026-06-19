from __future__ import annotations

import asyncio
import contextlib
import inspect
import json
import random
import re
import string
import time
import typing as t
from collections.abc import Awaitable, Callable
from dataclasses import replace
from datetime import datetime
from pathlib import Path

from loguru import logger

from ..tasks import TaskPool
from .callbacks import Callbacks
from .events import (
    AgentEvent,
    AssistantMessage,
    Final,
    IterationStart,
    LlmChunk,
    ReasoningDeltaChunk,
    StopChunk,
    TextDeltaChunk,
    ToolCall,
    ToolCallDeltaChunk,
    ToolResult,
    Usage,
    UsageChunk,
)
from .llm import LLMBackend
from .observers import Observer, RunJsonObserver
from .session import Session, ToolContext
from .tool import Tool, ToolRegistry

_ChunkSink = Callable[[LlmChunk], Awaitable[None]]
ObserverFn = Callable[[AgentEvent, Session], Awaitable[None]]
ObserverParam = ObserverFn | Observer | None

_SESSION_TYPED_FIELDS = ("trace_id", "span_id")

_MLFLOW_AVAILABLE: bool
try:
    import mlflow

    _MLFLOW_AVAILABLE = True
except ImportError:
    _MLFLOW_AVAILABLE = False

def _mlflow_trace_turn(span_type: str = "CHAT_MODEL"):

    if _MLFLOW_AVAILABLE:
        import mlflow

        return mlflow.trace(name="agent.turn", span_type=span_type)
    return _noop_decorator

def _mlflow_trace_tool():

    if _MLFLOW_AVAILABLE:
        import mlflow

        return mlflow.trace(name="tool", span_type="TOOL")
    return _noop_decorator

def _noop_decorator(fn=None, **__):

    if fn is not None:
        return fn
    return _noop_decorator

def _mlflow_active_span():

    if not _MLFLOW_AVAILABLE:
        return None
    try:
        import mlflow

        return mlflow.get_current_active_span()
    except Exception:
        return None

def _mlflow_observer_tracing_enabled(session: Session) -> bool:

    return _MLFLOW_AVAILABLE and session.state.get("_mlflow_active_span") is not None

_MISSING = object()

def _mlflow_set_chat_tools(span, tool_schemas):

    if span is None or not tool_schemas:
        return
    try:
        from mlflow.tracing import set_span_chat_tools

        set_span_chat_tools(span, tool_schemas)
    except Exception:
        pass

def _mlflow_maybe_set_token_usage(span, usage_chunk):

    if span is None:
        return
    if not (usage_chunk.prompt_tokens or usage_chunk.completion_tokens):
        return False
    try:
        from mlflow.tracing.constant import SpanAttributeKey

        key = SpanAttributeKey.CHAT_USAGE
        span.set_attribute(
            key,
            {
                "input_tokens": usage_chunk.prompt_tokens,
                "output_tokens": usage_chunk.completion_tokens,
                "total_tokens": usage_chunk.prompt_tokens
                + usage_chunk.completion_tokens,
            },
        )
        return True
    except Exception:
        return False

def _session_from_kwargs(session_kwargs: dict | None) -> Session:

    kw = dict(session_kwargs or {})
    typed = {k: kw.pop(k) for k in _SESSION_TYPED_FIELDS if k in kw}
    return Session(**typed, state=kw)

def _active_span_scope(session: Session):

    span = session.state.get("_mlflow_active_span")
    if span is None:
        return contextlib.nullcontext()

    if _mlflow_active_span() is not None:
        return contextlib.nullcontext()
    try:
        from mlflow.tracing.provider import with_active_span

        return with_active_span(span)
    except Exception:
        logger.debug("mlflow.with_active_span unavailable; span re-attachment skipped")
        return contextlib.nullcontext()

_CONTEXT_OVERFLOW_MARKERS = (
    "context length",
    "context window",
    "maximum context",
    "context_length_exceeded",
    "too many tokens",
    "prompt is too long",
    "reduce the length",
    "exceeds the maximum",
    "maximum number of tokens",
    "input is too long",
)

def classify_llm_exception(exc: BaseException) -> str:

    text = str(exc).lower()
    if any(marker in text for marker in _CONTEXT_OVERFLOW_MARKERS):
        return "context_overflow"
    return "llm_exception"

def _make_session_id(name: str, model: str | None = None) -> str:

    parts = [name]
    if model:
        short = re.sub(r"[^A-Za-z0-9.]+", "-", model.rsplit("/", 1)[-1]).strip("-")
        if short:
            parts.append(short)
    parts.append(datetime.now().strftime("%Y-%m-%d_%H-%M-%S"))
    parts.append("".join(random.choices(string.ascii_lowercase + string.digits, k=4)))
    return "-".join(parts)

class BaseAgent:


    name: str
    observer: ObserverParam = None

    def __init__(self) -> None:
        self.total_prompt_tokens = 0
        self.total_completion_tokens = 0
        self.total_reasoning_tokens = 0
        self.total_cached_tokens = 0
        self.total_tool_calls = 0
        self.total_tool_failures = 0
        self.total_turns = 0
        self.last_context_tokens = 0
        self.last_completion_tokens = 0
        self.last_cached_tokens = 0

        self.tokens_by_role_model: dict[tuple[str, str], dict[str, int]] = {}
        self.observer = RunJsonObserver()
        self.prompt: str | None = None

    def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]: ...

    async def _notify_observer(self, ev: AgentEvent, session: Session) -> None:
        if self.observer is None:
            return
        if isinstance(self.observer, Observer):
            await self.observer.on_event(ev, session)
        else:
            await self.observer(ev, session)

    def _child_self_reports(self, *children: "BaseAgent | None") -> bool:

        return (
            self.observer is not None
            and bool(children)
            and all(
                c is not None and getattr(c, "observer", None) is self.observer
                for c in children
            )
        )

class Agent(BaseAgent):


    def __init__(
        self,
        *,
        name: str,
        instruction: str,
        llm: LLMBackend,
        tools: t.Sequence[t.Callable | Tool | "MCPToolset"] = (),
        max_iterations: int | None = 300,
        completion_kwargs: dict | None = None,
        observer: ObserverParam = None,
        memory_path: Path | str | None = None,
        manage_mcp: bool = True,
        max_tool_result_chars: int | None = None,
        max_tool_calls: int | None = None,
        max_context_tokens: int | None = None,
        prompt: str | None = None,
        inject_budget: bool = False,
        callbacks: Callbacks | None = None,
    ) -> None:
        super().__init__()
        if observer is not None:
            self.observer = observer
        self.callbacks = callbacks
        self.name = name
        self.instruction = instruction
        self.llm = llm
        self.max_iterations = max_iterations
        self.completion_kwargs = completion_kwargs or {}
        self.memory_path = Path(memory_path) if memory_path else None
        self._manage_mcp = manage_mcp
        self.max_tool_result_chars = max_tool_result_chars
        self.max_tool_calls = max_tool_calls

        self.max_context_tokens = max_context_tokens
        self.prompt = prompt
        self.inject_budget = inject_budget
        mcp = [x for x in tools if hasattr(x, "list_tools")]
        self._mcp_toolsets: list[t.Any] = mcp
        self._static_tools: list[t.Callable | Tool] = [x for x in tools if x not in mcp]
        if self.memory_path is not None:
            self._static_tools = list(self._static_tools) + [
                self._make_write_memory_tool()
            ]
        self.tools = ToolRegistry(self._static_tools)
        self._mcp_expanded = False
        logger.info(
            "agent created | name={} model={} max_iterations={} max_tool_calls={} "
            "max_context_tokens={}",
            self.name,
            getattr(llm, "model", None),
            max_iterations,
            max_tool_calls,
            max_context_tokens,
        )

    def _read_memory(self) -> str:
        if self.memory_path is None or not self.memory_path.exists():
            return ""
        return self.memory_path.read_text()

    def _budget_block(self) -> str:

        tool_calls = (
            f"{self.max_tool_calls} total tool calls"
            if self.max_tool_calls is not None
            else "unlimited tool calls"
        )
        context = (
            f" and a context budget of {self.max_context_tokens} prompt tokens"
            if self.max_context_tokens is not None
            else ""
        )
        return (
            "## Budget\n"
            f"You have at most {self.max_iterations} assistant turns, "
            f"{tool_calls}{context} for this run. Plan your work so you can "
            "commit a final answer (or call your loop's done-signal tool) before "
            "the budget runs out — once exceeded the run terminates with no "
            "further chance to respond."
        )

    def _make_write_memory_tool(self) -> t.Callable:
        memory_path = self.memory_path
        agent_name = self.name

        def write_memory(paragraph: str) -> str:

            timestamp = datetime.now().isoformat(timespec="seconds")
            entry = f"\n## {timestamp} — {agent_name}\n\n{paragraph}\n"
            memory_path.parent.mkdir(parents=True, exist_ok=True)
            with memory_path.open("w") as f:
                f.write(entry)
            return "Memory written."

        return write_memory

    async def _expand_mcp_tools(self) -> None:
        if self._mcp_expanded or not self._mcp_toolsets:
            self._mcp_expanded = True
            return
        all_tools: list[Tool] = list(self.tools)
        for ts in self._mcp_toolsets:
            all_tools.extend(await ts.list_tools())
        self.tools = ToolRegistry(all_tools)
        self._mcp_expanded = True
        logger.info(
            "MCP tools expanded | agent={} static={} total={}",
            self.name,
            len(self._static_tools),
            len(all_tools),
        )

    async def aclose(self) -> None:
        if self._manage_mcp:
            for ts in self._mcp_toolsets:
                try:
                    await ts.aclose()
                except BaseException:
                    pass
        for tool in self._static_tools:
            fn = getattr(tool, "aclose", None)
            if fn is not None:
                try:
                    await fn()
                except BaseException:
                    pass
        self._mcp_expanded = False
        self.tools = ToolRegistry(self._static_tools)

    async def _consume_turn(
        self,
        query: list[dict],
        sink: _ChunkSink | None,
        session: Session,
    ) -> tuple[dict, UsageChunk]:

        text_parts: list[str] = []
        reasoning_parts: list[str] = []
        tc_acc: dict[int, dict] = {}
        usage = UsageChunk()

        async def _collect() -> None:
            nonlocal usage
            with _active_span_scope(session):
                async for chunk in self.llm.stream(
                    messages=query,
                    tools=self.tools.schemas,
                    **self.completion_kwargs,
                ):
                    if sink is not None:
                        await sink(chunk)
                    if isinstance(chunk, ReasoningDeltaChunk):
                        reasoning_parts.append(chunk.text)
                    elif isinstance(chunk, TextDeltaChunk):
                        text_parts.append(chunk.text)
                    elif isinstance(chunk, ToolCallDeltaChunk):
                        slot = tc_acc.setdefault(
                            chunk.index,
                            {"id": None, "name": None, "arguments": ""},
                        )
                        if chunk.call_id is not None:
                            slot["id"] = chunk.call_id
                        if chunk.name is not None:
                            slot["name"] = chunk.name
                        slot["arguments"] += chunk.arguments
                    elif isinstance(chunk, UsageChunk):
                        usage = chunk
                    elif isinstance(chunk, StopChunk):
                        pass

        try:
            await _collect()
        except asyncio.CancelledError:
            self._cancelled = True
        finally:
            if usage.prompt_tokens or usage.completion_tokens:
                self.total_prompt_tokens += usage.prompt_tokens
                self.total_completion_tokens += usage.completion_tokens
                self.total_reasoning_tokens += usage.reasoning_tokens
                self.total_cached_tokens += usage.cached_tokens
                self.last_context_tokens = usage.prompt_tokens
                self.last_completion_tokens = usage.completion_tokens
                self.last_cached_tokens = usage.cached_tokens

                _bd_add(
                    self.tokens_by_role_model,
                    (self.name, getattr(self.llm, "model", None) or "unknown"),
                    prompt=usage.prompt_tokens,
                    completion=usage.completion_tokens,
                    reasoning=usage.reasoning_tokens,
                    cached=usage.cached_tokens,
                    turns=1,
                )

        msg: dict = {"role": "assistant", "content": "".join(text_parts) or None}
        if reasoning_parts:
            msg["reasoning_content"] = "".join(reasoning_parts)
        if tc_acc:
            tool_calls: list[dict] = []
            for _, v in sorted(tc_acc.items()):
                raw = v["arguments"] or "{}"
                try:
                    json.loads(raw)
                    args_str = raw
                except json.JSONDecodeError as exc:

                    logger.warning(
                        "tool-call arguments are not valid JSON "
                        "(tool={name!r}, error={err}); falling back to '{{}}'. "
                        "Raw arguments: {raw!r}",
                        name=v["name"],
                        err=exc,
                        raw=raw,
                    )
                    args_str = "{}"
                tool_calls.append(
                    {
                        "id": v["id"],
                        "type": "function",
                        "function": {"name": v["name"], "arguments": args_str},
                    }
                )
            msg["tool_calls"] = tool_calls
        return msg, usage

    async def _execute_turn_inner(
        self,
        query: list[dict],
        session: Session,
        _chunk_sink: _ChunkSink | None,
        it: int,
        instruction: str,
    ) -> dict:

        span = _mlflow_active_span()

        if span is not None:
            history = self._system_message(session) + [
                m for m in session.messages if isinstance(m.get("content"), str)
            ]
            model = getattr(self.llm, "model", None)
            inputs: dict = {"messages": history}
            if model:
                inputs["model"] = model
            span.set_inputs(inputs)
            _mlflow_set_chat_tools(span, session.state.get("_tool_schemas"))
            span.set_attribute("agent.author", self.name)

        msg, llm_usage = await self._consume_turn(query, _chunk_sink, session)
        if self.callbacks is not None:
            replaced = await self.callbacks.after_model(
                ToolContext(session=session), msg
            )
            if replaced is not None:
                msg = replaced
        session.append(msg)

        tool_results: list[dict] = []
        ctx = ToolContext(session=session)
        for tc in msg.get("tool_calls") or []:
            name = tc["function"]["name"]
            arguments = _safe_load_args(tc["function"]["arguments"])
            result = await self._dispatch_one_tool_inner(
                tc["id"], name, arguments, session, ctx
            )
            tool_results.append(result)

        if span is not None:
            answer: dict = {"role": "assistant", "content": msg.get("content") or ""}
            if msg.get("tool_calls"):
                answer["tool_calls"] = [
                    {
                        "id": tc["id"],
                        "type": "function",
                        "function": {
                            "name": tc["function"]["name"],
                            "arguments": tc["function"]["arguments"],
                        },
                    }
                    for tc in msg["tool_calls"]
                ]
            outputs: dict = {
                "choices": [
                    {
                        "index": 0,
                        "message": answer,
                        "finish_reason": "tool_calls"
                        if msg.get("tool_calls")
                        else "stop",
                    }
                ]
            }
            model = getattr(self.llm, "model", None)
            if model:
                outputs["model"] = model
            span.set_outputs(outputs)

            if _mlflow_maybe_set_token_usage(span, llm_usage):

                session.state["_mlflow_turn_span_has_token_usage"] = True

        return {
            "msg": msg,
            "llm_usage": llm_usage,
            "tool_results": tool_results,
        }

    async def _dispatch_one_tool_inner(
        self,
        call_id: str,
        name: str,
        arguments: dict,
        session: Session,
        ctx: ToolContext,
    ) -> dict:

        return await self._dispatch_one_tool_body(
            call_id, name, arguments, session, ctx
        )

    async def _dispatch_one_tool_body(
        self,
        call_id: str,
        name: str,
        arguments: dict,
        session: Session,
        ctx: ToolContext,
    ) -> dict:
        span = _mlflow_active_span()
        if span is not None:
            span.set_inputs(arguments)
            span.set_attribute("tool.call_id", call_id)

        self.total_tool_calls += 1

        logger.debug(
            "tool dispatch | agent={} tool={} args={}",
            self.name, name, list(arguments.keys()),
        )

        result: str | None = None
        is_error = False
        started = time.monotonic()
        if self.callbacks is not None:
            result = await self.callbacks.before_tool(ctx, name, arguments)
        if result is not None:
            logger.debug(
                "tool short-circuited by before_tool callback | agent={} tool={}",
                self.name, name,
            )
        if result is None:
            result, is_error = await self.tools.dispatch(name, arguments, context=ctx)
        if ctx.escalate:
            session.state["_escalate"] = True
        logger.debug(
            "tool result | agent={} tool={} is_error={} len={} elapsed={:.0f}ms",
            self.name, name, is_error, len(str(result)),
            (time.monotonic() - started) * 1000,
        )

        sub_delta = session.state.pop("_subagent_counter_delta", None)
        if sub_delta:
            for c, v in sub_delta.items():
                setattr(self, c, getattr(self, c) + v)
        sub_bd = session.state.pop("_subagent_breakdown_delta", None)
        if sub_bd:
            _bd_merge(self.tokens_by_role_model, sub_bd)

        if self.callbacks is not None:
            replaced = await self.callbacks.after_tool(
                ctx, name, arguments, result, is_error
            )
            if replaced is not None:
                result = replaced

        if is_error:
            self.total_tool_failures += 1
            logger.warning(
                "tool failed | agent={} tool={} failures={}",
                self.name, name, self.total_tool_failures,
            )

        if span is not None:
            span.set_outputs(str(result)[:20000])
            if is_error:
                span.set_status("ERROR")

            try:
                from mlflow.tracing.constant import SpanAttributeKey

                span.set_attribute(SpanAttributeKey.FUNCTION_NAME, name)
            except Exception:
                pass

        return {
            "call_id": call_id,
            "name": name,
            "arguments": arguments,
            "response": result,
            "is_error": is_error,
        }

    @staticmethod
    def _system_message(session: Session) -> list[dict]:
        system = session.state.get("_system_prompt")
        if isinstance(system, str) and system:
            return [{"role": "system", "content": system}]
        return []

    async def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
        _chunk_sink: _ChunkSink | None = None,
    ) -> t.AsyncIterator[AgentEvent]:

        if session is None:
            session = _session_from_kwargs(session_kwargs)

        session.state.setdefault(
            "session_id",
            _make_session_id(self.name, getattr(self.llm, "model", None)),
        )
        self._cancelled = False
        logger.debug(
            "agent run start | name={} session={} prompt_len={}",
            self.name,
            session.state.get("session_id"),
            len(prompt),
        )
        await self._expand_mcp_tools()

        session.state["_prompt"] = prompt
        session.append({"role": "user", "content": prompt})

        with session.enter_run_scope():
            try:
                async for ev in self._run_loop(session, _chunk_sink):
                    yield ev
            except asyncio.CancelledError:
                ev_final = Final(
                    author=self.name,
                    text="(cancelled)",
                    is_error=True,
                    error_kind="cancelled",
                )
                yield ev_final
                try:
                    await asyncio.shield(self._notify_observer(ev_final, session))
                except asyncio.CancelledError:
                    pass
            except GeneratorExit:

                ev_final = Final(
                    author=self.name,
                    text="(closed)",
                    is_error=True,
                    error_kind="closed",
                )
                try:
                    await asyncio.shield(self._notify_observer(ev_final, session))
                except Exception:
                    pass
                raise
            except Exception as exc:

                ev_final = Final(
                    author=self.name,
                    text=f"(error: {exc})",
                    is_error=True,
                    error_kind="exception",
                )
                yield ev_final
                try:
                    await asyncio.shield(self._notify_observer(ev_final, session))
                except Exception:
                    pass
                raise

    async def _emit_final(
        self, session: Session, ev_f: Final
    ) -> t.AsyncIterator[Final]:

        if self.callbacks is not None:
            replaced = await self.callbacks.after_agent(
                ToolContext(session=session), ev_f
            )
            if replaced is not None:
                ev_f = replaced
        yield ev_f
        await self._notify_observer(ev_f, session)

    async def _run_loop(
        self,
        session: Session,
        _chunk_sink: _ChunkSink | None,
    ) -> t.AsyncIterator[AgentEvent]:

        instruction = self.instruction
        past_memory = self._read_memory()
        if past_memory and session.messages:
            last = session.messages[-1]
            if last.get("role") == "user":
                content = last.get("content", "")
                last["content"] = (
                    "### Memory of past work\n"
                    f"{past_memory}\n\n---\n"
                    f"{content}"
                )
                session.state["_prompt"] = last["content"]
        if self.inject_budget:
            instruction = f"{instruction}\n\n---\n{self._budget_block()}"

        session.state["_system_prompt"] = instruction
        session.state["_model"] = getattr(self.llm, "model", None)
        try:
            session.state["_tool_schemas"] = self.tools.schemas
        except Exception:
            pass

        if self.callbacks is not None:
            short = await self.callbacks.before_agent(
                ToolContext(session=session), session.state.get("_prompt", "")
            )
            if short is not None:
                async for e in self._emit_final(session, short):
                    yield e
                return

        escalated = False
        for it in range(self.max_iterations):
            self.total_turns += 1

            if (
                self.max_context_tokens is not None
                and self.last_context_tokens >= self.max_context_tokens
            ):
                logger.warning(
                    "max_context reached | agent={} tokens={} limit={}",
                    self.name,
                    self.last_context_tokens,
                    self.max_context_tokens,
                )
                ev_f = Final(
                    author=self.name,
                    text="(max_context reached)",
                    is_error=True,
                    error_kind="max_context",
                    escalate=escalated,
                )
                async for e in self._emit_final(session, ev_f):
                    yield e
                return
            logger.debug(
                "iteration start | agent={} it={}/{}",
                self.name,
                it + 1,
                self.max_iterations,
            )
            ev = IterationStart(author=self.name, iteration=it + 1)
            yield ev
            await self._notify_observer(ev, session)

            query = [{"role": "system", "content": instruction}, *session.messages]
            if self.callbacks is not None:
                replaced_q = await self.callbacks.before_model(
                    ToolContext(session=session), query
                )
                if replaced_q is not None:
                    query = replaced_q

            try:
                with _active_span_scope(session):
                    turn_fn = self._execute_turn_inner
                    if _mlflow_observer_tracing_enabled(session):
                        import mlflow

                        turn_fn = mlflow.trace(
                            name="agent.turn", span_type="CHAT_MODEL"
                        )(turn_fn)
                    turn = await turn_fn(
                        query, session, _chunk_sink, it + 1, instruction
                    )
            except Exception as exc:
                logger.error(
                    "LLM turn failed | agent={} iteration={} exc={}: {}",
                    self.name,
                    it + 1,
                    type(exc).__name__,
                    exc,
                )
                ev_f = Final(
                    author=self.name,
                    text=f"(error: {exc})",
                    is_error=True,
                    error_kind=classify_llm_exception(exc),
                    escalate=escalated,
                )
                async for e in self._emit_final(session, ev_f):
                    yield e
                return

            msg = turn["msg"]
            llm_usage = turn["llm_usage"]
            tool_results = turn["tool_results"]

            content = msg.get("content") or ""
            reasoning = msg.get("reasoning_content")
            tc_events = [
                ToolCall(
                    author=self.name,
                    call_id=tc["id"],
                    name=tc["function"]["name"],
                    arguments=_safe_load_args(tc["function"]["arguments"]),
                )
                for tc in (msg.get("tool_calls") or [])
            ]

            ev_am = AssistantMessage(
                author=self.name,
                text=content,
                tool_calls=tc_events,
                reasoning=reasoning,
            )
            yield ev_am
            await self._notify_observer(ev_am, session)

            if llm_usage.prompt_tokens or llm_usage.completion_tokens:
                ev_u = Usage(
                    author=self.name,
                    prompt_tokens=llm_usage.prompt_tokens,
                    completion_tokens=llm_usage.completion_tokens,
                    reasoning_tokens=llm_usage.reasoning_tokens,
                    cached_tokens=llm_usage.cached_tokens,
                    model=getattr(self.llm, "model", None),
                )
                yield ev_u
                await self._notify_observer(ev_u, session)

            if not tc_events:
                logger.debug(
                    "no tool calls — finishing | agent={} it={}",
                    self.name,
                    it + 1,
                )
                ev_f = Final(author=self.name, text=content, escalate=escalated)
                async for e in self._emit_final(session, ev_f):
                    yield e
                return

            tool_call_count = session.state.get("_tool_call_count", 0)
            if (
                self.max_tool_calls is not None
                and tool_call_count + len(tc_events) > self.max_tool_calls
            ):
                logger.warning(
                    "max_tool_calls exceeded | agent={} count={} limit={}",
                    self.name,
                    tool_call_count + len(tc_events),
                    self.max_tool_calls,
                )
                escalated = True
                session.state["_escalate"] = True
                ev_f = Final(
                    author=self.name,
                    text="(max_tool_calls reached)",
                    is_error=True,
                    error_kind="max_tool_calls",
                    escalate=True,
                )
                async for e in self._emit_final(session, ev_f):
                    yield e
                return

            for tr in tool_results:
                session.state["_tool_call_count"] = (
                    session.state.get("_tool_call_count", 0) + 1
                )
                yield ToolCall(
                    author=self.name,
                    call_id=tr["call_id"],
                    name=tr["name"],
                    arguments=tr["arguments"],
                )
                await self._notify_observer(
                    ToolCall(
                        author=self.name,
                        call_id=tr["call_id"],
                        name=tr["name"],
                        arguments=tr["arguments"],
                    ),
                    session,
                )
                ev_tr = ToolResult(
                    author=self.name,
                    call_id=tr["call_id"],
                    name=tr["name"],
                    response=tr["response"],
                    is_error=tr["is_error"],
                )
                yield ev_tr
                await self._notify_observer(ev_tr, session)
                session.append(
                    {
                        "role": "tool",
                        "tool_call_id": tr["call_id"],
                        "content": tr["response"],
                    }
                )
                if session.state.get("_escalate"):
                    escalated = True

            if escalated:
                logger.debug(
                    "tool requested escalation — finishing | agent={} it={}",
                    self.name,
                    it + 1,
                )
                final_text = content
                if not final_text and tool_results:
                    final_text = str(tool_results[-1].get("response") or "")
                ev_f = Final(author=self.name, text=final_text, escalate=True)
                async for e in self._emit_final(session, ev_f):
                    yield e
                return

            if getattr(self, "_cancelled", False):
                logger.warning(
                    "deferred cancellation detected | agent={} iteration={}",
                    self.name,
                    it + 1,
                )
                ev_f = Final(
                    author=self.name,
                    text=content or "(cancelled)",
                    is_error=True,
                    error_kind="cancelled",
                    escalate=escalated,
                )
                async for e in self._emit_final(session, ev_f):
                    yield e
                return

        logger.warning(
            "max_iterations reached | agent={} max={}",
            self.name,
            self.max_iterations,
        )
        ev_f = Final(
            author=self.name,
            text="(max_iterations reached)",
            is_error=True,
            error_kind="max_iterations",
            escalate=escalated,
        )
        async for e in self._emit_final(session, ev_f):
            yield e

    async def stream(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[LlmChunk | AgentEvent]:


        await self._expand_mcp_tools()

        queue: asyncio.Queue = asyncio.Queue()
        DONE = object()

        async def _sink(chunk: LlmChunk) -> None:
            await queue.put(chunk)

        async def _drive() -> None:
            try:
                async for ev in self.run(
                    prompt,
                    session_kwargs=session_kwargs,
                    session=session,
                    _chunk_sink=_sink,
                ):
                    await queue.put(ev)
            finally:
                await queue.put(DONE)

        task = asyncio.create_task(_drive())
        try:
            while True:
                item = await queue.get()
                if item is DONE:
                    break
                yield item
            await task
        finally:
            if not task.done():
                task.cancel()
                try:
                    await task
                except (asyncio.CancelledError, Exception):
                    pass

_WORKER_COUNTERS = (
    "total_prompt_tokens",
    "total_completion_tokens",
    "total_reasoning_tokens",
    "total_cached_tokens",
    "total_tool_calls",
    "total_tool_failures",
    "total_turns",
)
_WORKER_LAST = ("last_context_tokens", "last_completion_tokens", "last_cached_tokens")

_BD_FIELDS = ("prompt", "completion", "reasoning", "cached", "turns")

def _bd_slot(bd: dict, key: tuple) -> dict:
    return bd.setdefault(key, {f: 0 for f in _BD_FIELDS})

def _bd_add(bd: dict, key: tuple, **counts: int) -> None:

    slot = _bd_slot(bd, key)
    for f, v in counts.items():
        slot[f] += v

def _bd_merge(dst: dict, src: dict) -> None:

    for key, vals in src.items():
        slot = _bd_slot(dst, key)
        for f in _BD_FIELDS:
            slot[f] += vals.get(f, 0)

def _bd_snapshot(bd: dict) -> dict:

    return {key: dict(vals) for key, vals in bd.items()}

def _bd_delta(before: dict, after: dict) -> dict:

    out: dict = {}
    for key, vals in after.items():
        base = before.get(key, {})
        out[key] = {f: vals.get(f, 0) - base.get(f, 0) for f in _BD_FIELDS}
    return out

def _child_session_kwargs(outer: Session) -> dict:

    return {"trace_id": outer.trace_id, **outer.state}

SummarizeFn = Callable[[Final, list[Final], int], str]

BuildPromptFn = Callable[[str, str, int], str]

AcceptStopFn = Callable[[Final, "Session"], "bool | Awaitable[bool]"]

IterationGateFn = Callable[[int], "bool | Awaitable[bool]"]

OnIterationEndFn = Callable[["Session", int, Final], "bool | Awaitable[bool]"]

def _loop_now() -> float:

    return asyncio.get_event_loop().time()

def _default_loop_summarize(prev: Final, episodes: list[Final], i: int) -> str:

    return prev.text or ""

def _default_loop_build_prompt(original: str, carryover: str, i: int) -> str:

    if not carryover:
        return original
    return f"{original}\n\n---\n## Prior iteration(s)\n{carryover}"

class LoopAgent(BaseAgent):


    def __init__(
        self,
        *,
        name: str,
        worker: BaseAgent,
        max_iterations: int = 3,
        summarize: SummarizeFn | None = None,
        build_prompt: BuildPromptFn | None = None,
        accept_stop: AcceptStopFn | None = None,
        iteration_gate: IterationGateFn | None = None,
        on_iteration_end: OnIterationEndFn | None = None,
        episode_timeout: float | None = None,
        observer: ObserverParam = None,
    ) -> None:
        super().__init__()
        if observer is not None:
            self.observer = observer
        self.name = name
        self.worker = worker
        self.max_iterations = max_iterations

        self.episode_timeout = episode_timeout

        self.accept_stop = accept_stop

        self.iteration_gate = iteration_gate

        self.on_iteration_end = on_iteration_end

        self._episodic = summarize is not None or build_prompt is not None
        self.summarize = summarize or _default_loop_summarize
        self.build_prompt = build_prompt or _default_loop_build_prompt
        logger.info(
            "loop agent created | name={} worker={} max_episodes={} episodic={} timeout={}",
            self.name,
            worker.name,
            max_iterations,
            self._episodic,
            episode_timeout,
        )

    def _reset_worker_counters(self) -> None:
        for c in _WORKER_COUNTERS:
            setattr(self.worker, c, 0)
        for c in _WORKER_LAST:
            setattr(self.worker, c, 0)

        self.worker.tokens_by_role_model = {}

    def _absorb_worker_counters(self) -> None:
        for c in _WORKER_COUNTERS:
            setattr(self, c, getattr(self, c) + getattr(self.worker, c))
        for c in _WORKER_LAST:
            setattr(self, c, getattr(self.worker, c))
        _bd_merge(self.tokens_by_role_model, self.worker.tokens_by_role_model)

    async def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:
        outer = session or _session_from_kwargs(session_kwargs)
        outer.state["_prompt"] = prompt
        outer.state.setdefault("session_id", _make_session_id(self.name))
        with outer.enter_run_scope():
            try:
                async for ev in self._run_loop(prompt, outer, stream=False):
                    yield ev
            except asyncio.CancelledError:
                ev_final = Final(
                    author=self.name,
                    text="(cancelled)",
                    is_error=True,
                    error_kind="cancelled",
                )
                yield ev_final
                await self._notify_observer(ev_final, outer)

    async def stream(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[LlmChunk | AgentEvent]:

        outer = session or _session_from_kwargs(session_kwargs)
        outer.state["_prompt"] = prompt
        outer.state.setdefault("session_id", _make_session_id(self.name))
        with outer.enter_run_scope():
            async for ev in self._run_loop(prompt, outer, stream=True):
                yield ev

    async def _run_loop(
        self, prompt: str, outer: Session, *, stream: bool
    ) -> t.AsyncIterator[LlmChunk | AgentEvent]:
        worker_stream = getattr(self.worker, "stream", None) if stream else None
        history: list[Final] = []
        last_final = Final(author=self.name, text="")

        relay_worker = not self._child_self_reports(self.worker)

        outer.state["_model"] = getattr(
            getattr(self.worker, "llm", None), "model", None
        )
        outer.state["_is_loop_agent"] = True

        for i in range(1, self.max_iterations + 1):
            if self.iteration_gate is not None:
                allowed = self.iteration_gate(i)
                if inspect.isawaitable(allowed):
                    allowed = await allowed
                if not allowed:
                    break
            outer.state["_loop_iteration"] = i
            ev = IterationStart(author=self.name, iteration=i)
            yield ev
            await self._notify_observer(ev, outer)

            if self._episodic:
                carryover = self.summarize(last_final, history, i) if history else ""
                iter_prompt = self.build_prompt(prompt, carryover, i)
            else:
                iter_prompt = prompt

            child_kwargs = {
                **_child_session_kwargs(outer),
                "_loop_iteration": i,
                "_mlflow_new_trace": True,
            }
            self._reset_worker_counters()

            iter_final: Final | None = None
            iter_events = (
                worker_stream(iter_prompt, session_kwargs=child_kwargs)
                if worker_stream is not None
                else self.worker.run(iter_prompt, session_kwargs=child_kwargs)
            )

            deadline = (
                _loop_now() + self.episode_timeout
                if self.episode_timeout is not None
                else None
            )
            ev_iter = iter_events.__aiter__()
            while True:
                try:
                    if deadline is not None:
                        remaining = deadline - _loop_now()
                        if remaining <= 0:
                            raise asyncio.TimeoutError
                        sub_ev = await asyncio.wait_for(ev_iter.__anext__(), remaining)
                    else:
                        sub_ev = await ev_iter.__anext__()
                except StopAsyncIteration:
                    break
                except asyncio.TimeoutError:
                    logger.info(
                        "episode timeout | loop={} episode={} budget={}s",
                        self.name,
                        i,
                        self.episode_timeout,
                    )
                    aclose = getattr(ev_iter, "aclose", None)
                    if aclose is not None:
                        try:
                            await aclose()
                        except Exception:
                            pass
                    if iter_final is None:
                        iter_final = Final(
                            author=self.name,
                            text=f"(episode timeout: exceeded {self.episode_timeout:.0f}s)",
                            is_error=True,
                            error_kind="episode_timeout",
                        )
                    break
                if isinstance(sub_ev, Final):
                    iter_final = sub_ev
                    continue
                if isinstance(sub_ev, IterationStart):
                    continue
                yield sub_ev
                if relay_worker and isinstance(sub_ev, AgentEvent):
                    await self._notify_observer(sub_ev, outer)

            self._absorb_worker_counters()
            if iter_final is not None:
                last_final = iter_final
                history.append(iter_final)
            if last_final.escalate:
                accepted = True
                if self.accept_stop is not None:
                    verdict = self.accept_stop(last_final, outer)
                    if inspect.isawaitable(verdict):
                        verdict = await verdict
                    accepted = bool(verdict)
                if accepted:
                    logger.info(
                        "escalation accepted | loop={} episode={}",
                        self.name,
                        i,
                    )
                    outer.state["_escalate"] = True
                    break

                logger.debug(
                    "escalation rejected | loop={} episode={}",
                    self.name,
                    i,
                )
                feedback = outer.state.pop("_loop_rejected_stop_feedback", None)
                text = last_final.text
                if isinstance(feedback, str) and feedback:
                    text = f"{text}\n\n{feedback}" if text else feedback
                last_final = replace(last_final, text=text, escalate=False)

            if self.on_iteration_end is not None:
                stop = self.on_iteration_end(outer, i, last_final)
                if inspect.isawaitable(stop):
                    stop = await stop
                if stop:
                    break

        ev_f = Final(
            author=self.name,
            text=last_final.text,
            is_error=last_final.is_error,
            error_kind=last_final.error_kind,
            escalate=last_final.escalate,
        )
        yield ev_f
        await self._notify_observer(ev_f, outer)

    async def aclose(self) -> None:
        aclose = getattr(self.worker, "aclose", None)
        if aclose is not None:
            try:
                await aclose()
            except BaseException:
                pass

class _AgentOutcome:


    __slots__ = ("final", "success")

    def __init__(self, final: Final | None, success: bool) -> None:
        self.final = final
        self.success = success

    def __bool__(self) -> bool:
        return self.success

def _default_parallel_aggregate(results: list[tuple[str, t.Any]]) -> str:
    parts: list[str] = []
    for name, result in results:
        if isinstance(result, _AgentOutcome):
            result = result.final
        if isinstance(result, BaseException):
            parts.append(f"[{name}] ERROR: {result}")
        elif isinstance(result, Final):
            tag = f" ERROR({result.error_kind or '?'})" if result.is_error else ""
            parts.append(f"[{name}]{tag} {result.text}")
        elif result is None:
            parts.append(f"[{name}] (no final)")
        else:
            parts.append(f"[{name}] {result}")
    return "\n".join(parts)

class ParallelAgent(BaseAgent):


    STRATEGIES = (
        "wait_for_all",
        "wait_for_all_successful",
        "wait_for_first_success",
        "wait_until_first_failure_or_all_success",
    )

    def __init__(
        self,
        *,
        name: str,
        agents: list[BaseAgent],
        strategy: str = "wait_for_all",
        max_concurrent: int | None = None,
        is_success: Callable[[Final], bool] | None = None,
        aggregate: Callable[[list[tuple[str, t.Any]]], str] | None = None,
        observer: ObserverParam = None,
    ) -> None:
        super().__init__()
        if not agents:
            raise ValueError("ParallelAgent requires at least one subagent")
        if strategy not in self.STRATEGIES:
            raise ValueError(
                f"unknown strategy {strategy!r}; must be one of {self.STRATEGIES}"
            )
        if observer is not None:
            self.observer = observer
        self.name = name
        self.agents = agents
        self.strategy = strategy
        self.max_concurrent = max_concurrent
        self.is_success = is_success or (
            lambda f: bool(f and not f.is_error and f.text and f.text.strip())
        )
        self.aggregate = aggregate or _default_parallel_aggregate

    async def run(
        self,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
        session: Session | None = None,
    ) -> t.AsyncIterator[AgentEvent]:
        outer = session or _session_from_kwargs(session_kwargs)

        outer.state["_prompt"] = prompt or "\n\n".join(
            f"[{a.name}] {a.prompt}" for a in self.agents if a.prompt
        )

        outer.state.setdefault("session_id", _make_session_id(self.name))
        try:
            with outer.enter_run_scope():
                async for ev in self._run_fanout(prompt, outer):
                    yield ev
        except asyncio.CancelledError:
            self.cancel_all()
            raise

    async def _run_fanout(
        self, prompt: str, outer: Session
    ) -> t.AsyncIterator[AgentEvent]:

        ev_start = IterationStart(author=self.name, iteration=1, chat_turn=False)
        yield ev_start
        await self._notify_observer(ev_start, outer)

        queue: asyncio.Queue = asyncio.Queue()
        SENTINEL = object()
        child_sessions: list[Session] = []
        is_success = self.is_success

        relay_children = not self._child_self_reports(*self.agents)

        counter_baseline = [
            {c: getattr(agent, c, 0) for c in _WORKER_COUNTERS} for agent in self.agents
        ]
        breakdown_baseline = [
            _bd_snapshot(getattr(agent, "tokens_by_role_model", {}))
            for agent in self.agents
        ]

        child_kwargs_template = _child_session_kwargs(outer)

        def _make_wrap(agent: BaseAgent):
            async def _wrap() -> _AgentOutcome:
                child = _session_from_kwargs(child_kwargs_template)
                child_sessions.append(child)
                last_final: Final | None = None
                agent_prompt = agent.prompt or prompt
                try:
                    async for sub_ev in agent.run(agent_prompt, session=child):
                        await queue.put(sub_ev)
                        if isinstance(sub_ev, Final):
                            last_final = sub_ev
                except asyncio.CancelledError:
                    ev_final = Final(
                        author=agent.name,
                        text="(cancelled)",
                        is_error=True,
                        error_kind="cancelled",
                    )
                    try:
                        await asyncio.shield(queue.put(ev_final))
                    except asyncio.CancelledError:
                        pass
                    try:
                        await asyncio.shield(agent._notify_observer(ev_final, child))
                    except asyncio.CancelledError:
                        pass
                    last_final = ev_final
                success = last_final is not None and is_success(last_final)
                return _AgentOutcome(final=last_final, success=success)

            return _wrap

        pool = TaskPool(max_concurrent=self.max_concurrent)
        self._pool = pool
        for agent in self.agents:
            pool.submit(_make_wrap(agent), name=agent.name)

        strategy_method = getattr(pool, self.strategy)

        async def _runner() -> t.Any:
            try:
                return await strategy_method()
            finally:
                await queue.put(SENTINEL)

        runner_task = asyncio.create_task(_runner())
        raw: t.Any = None
        try:
            while True:
                item = await queue.get()
                if item is SENTINEL:
                    while not queue.empty():
                        leftover = queue.get_nowait()
                        if leftover is SENTINEL:
                            continue
                        if isinstance(leftover, (IterationStart, Final)):
                            continue
                        yield leftover
                        if relay_children:
                            await self._notify_observer(leftover, outer)
                    break
                if isinstance(item, (IterationStart, Final)):
                    continue
                yield item
                if relay_children:
                    await self._notify_observer(item, outer)
            raw = await runner_task
        finally:
            if not runner_task.done():
                runner_task.cancel()
                try:
                    await runner_task
                except (asyncio.CancelledError, Exception):
                    pass

        if self.strategy == "wait_for_first_success":
            if raw is None:
                results: list[tuple[str, t.Any]] = []
            else:

                winner_final = raw.final if isinstance(raw, _AgentOutcome) else raw
                winner_name = (
                    winner_final.author
                    if isinstance(winner_final, Final)
                    else self.name
                )
                results = [(winner_name, raw)]
        else:
            results = list(raw or [])

        outer.state["_child_sessions"] = child_sessions
        any_escalate = False
        for child in child_sessions:
            if child.state.get("_escalate"):
                outer.state["_escalate"] = True
                any_escalate = True
                break

        all_failed = True
        for _, r in results:
            if isinstance(r, _AgentOutcome):
                if r.success:
                    all_failed = False
                    break
            elif isinstance(r, Exception):
                continue
            elif isinstance(r, Final):
                if not r.is_error:
                    all_failed = False
                    break
            elif r:
                all_failed = False
                break

        for agent, base, bd_base in zip(
            self.agents, counter_baseline, breakdown_baseline
        ):
            for c in _WORKER_COUNTERS:
                setattr(self, c, getattr(self, c) + (getattr(agent, c, 0) - base[c]))
            _bd_merge(
                self.tokens_by_role_model,
                _bd_delta(bd_base, getattr(agent, "tokens_by_role_model", {})),
            )

        ev_f = Final(
            author=self.name,
            text=self.aggregate(results),
            is_error=all_failed,
            error_kind="all_failed" if all_failed else None,
            escalate=any_escalate,
        )
        yield ev_f
        await self._notify_observer(ev_f, outer)

    def cancel_all(self) -> None:

        pool = getattr(self, "_pool", None)
        if pool is not None:
            pool.cancel_all()

    async def aclose(self) -> None:
        for agent in self.agents:
            aclose = getattr(agent, "aclose", None)
            if aclose is not None:
                try:
                    await aclose()
                except BaseException:
                    pass

def _safe_load_args(raw: str | dict) -> dict:
    if isinstance(raw, dict):
        return raw
    try:
        return json.loads(raw or "{}")
    except json.JSONDecodeError:
        return {"_raw": raw}

class SubagentTool:


    def __init__(
        self,
        agent: BaseAgent,
        *,
        name: str | None = None,
        description: str | None = None,
    ) -> None:
        self._agent = agent
        self.__name__ = name or agent.name
        self.__doc__ = description or f"Delegate a task to the {agent.name} agent."

    async def __call__(
        self,
        prompt: str,
        tool_context: ToolContext | None = None,
    ) -> str:
        kwargs: dict = {}
        if tool_context is not None:
            kwargs["trace_id"] = tool_context.trace_id
            kwargs.update(tool_context.state)

        counter_base = {c: getattr(self._agent, c, 0) for c in _WORKER_COUNTERS}
        bd_base = _bd_snapshot(getattr(self._agent, "tokens_by_role_model", {}))

        last_final = ""
        async for event in self._agent.run(prompt, session_kwargs=kwargs):
            if isinstance(event, Final):
                last_final = event.text

        if tool_context is not None:
            tool_context.state["_subagent_counter_delta"] = {
                c: getattr(self._agent, c, 0) - counter_base[c]
                for c in _WORKER_COUNTERS
            }
            tool_context.state["_subagent_breakdown_delta"] = _bd_delta(
                bd_base, getattr(self._agent, "tokens_by_role_model", {})
            )
        return last_final
