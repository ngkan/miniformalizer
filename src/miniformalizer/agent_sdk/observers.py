from __future__ import annotations

import abc
import asyncio
import dataclasses
import json
import os
import time
from collections.abc import Awaitable, Callable
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from loguru import logger

from .events import (
    AgentEvent,
    AssistantMessage,
    Final,
    IterationStart,
    ToolCall,
    ToolResult,
    Usage,
)
from .session import Session, register_run_scope

def write_token_report(
    breakdown: dict,
    path: "str | Path",
    *,
    run_id: str | None = None,
    agents: int | None = None,
    episodes: int | None = None,
    per_run_stats: dict | None = None,
) -> "Path | None":

    try:
        out = Path(path)
        out.parent.mkdir(parents=True, exist_ok=True)
        totals = {
            "prompt": 0,
            "completion": 0,
            "reasoning": 0,
            "cached": 0,
            "turns": 0,
            "runs": 0,
        }
        rows = []
        for (role, model), v in sorted(breakdown.items()):
            rows.append({"role": role, "model": model, **v})
            for k in totals:
                totals[k] += v.get(k, 0)
        payload = {
            "run_id": run_id,
            "timestamp": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "totals": totals,
            "by_role_model": rows,
        }
        if agents is not None:
            payload["agents"] = agents
        if episodes is not None:
            payload["episodes"] = episodes
        if per_run_stats is not None:
            payload["per_run_stats"] = per_run_stats
        out.write_text(json.dumps(payload, indent=2, default=str))
        return out
    except Exception:
        return None

class Observer(abc.ABC):


    @abc.abstractmethod
    async def on_event(self, event: AgentEvent, session: Session) -> None:

        ...

class CompositeObserver(Observer):


    def __init__(
        self, *observers: Observer | Callable[[AgentEvent, Session], Awaitable[None]]
    ) -> None:
        self._observers: list[
            Observer | Callable[[AgentEvent, Session], Awaitable[None]]
        ] = list(observers)

    async def on_event(self, event: AgentEvent, session: Session) -> None:
        for obs in self._observers:
            if isinstance(obs, Observer):
                await obs.on_event(event, session)
            else:
                await obs(event, session)

class JsonlObserver(Observer):


    def __init__(self, path: str | Path, *, flush_after: int = 1) -> None:
        self._path = Path(path)
        self._flush_after = flush_after
        self._count = 0

    async def on_event(self, event: AgentEvent, session: Session) -> None:
        record = _event_record(event, session)
        line = json.dumps(record, default=str) + "\n"
        await asyncio.to_thread(self._write_line, line)

    def _write_line(self, line: str) -> None:
        self._path.parent.mkdir(parents=True, exist_ok=True)
        with open(self._path, "a") as f:
            f.write(line)
        self._count += 1
        if self._count % self._flush_after == 0:

            pass

def _event_record(event: AgentEvent, session: Session) -> dict[str, Any]:
    fields = dataclasses.asdict(event)
    return {
        "type": type(event).__name__,
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "trace_id": session.trace_id,
        "span_id": session.span_id,
        **fields,
    }

class MLflowObserver(Observer):


    _autolog_called: bool = False

    def __init__(
        self,
        *,
        mlflow: Any | None = None,
        experiment_name: str | None = None,
        enable_autolog: bool = False,
        log_chat_artifact: bool = True,
        parent_run_id: str | None = None,
    ) -> None:
        if mlflow is None:
            try:
                import mlflow as _mlflow

                mlflow = _mlflow
            except ImportError as e:
                raise RuntimeError(
                    "MLflowObserver requires `mlflow`; install it or pass "
                    "an explicit mlflow module."
                ) from e
        self._mlflow = mlflow

        if (
            "MLFLOW_TRACE_TIMEOUT_SECONDS" not in os.environ
            and "MLFLOW_TRACE_BUFFER_TTL_SECONDS" not in os.environ
        ):
            os.environ["MLFLOW_TRACE_TIMEOUT_SECONDS"] = str(24 * 3600)
        self._experiment_name = experiment_name
        self._log_chat_artifact = log_chat_artifact

        self._parent_run_id = parent_run_id

        if enable_autolog and not MLflowObserver._autolog_called:
            mlflow.openai.autolog()
            MLflowObserver._autolog_called = True

        self._client = mlflow.MlflowClient()

        self._experiment_id: str | None = None
        if experiment_name:
            exp = self._client.get_experiment_by_name(experiment_name)
            self._experiment_id = (
                exp.experiment_id
                if exp is not None
                else self._client.create_experiment(experiment_name)
            )

        self._runs: dict[int, dict[str, Any]] = {}

        self._run_by_mlflow_id: dict[str, dict[str, Any]] = {}

        _ensure_mlflow_run_scope()

        self.breakdown: dict[tuple[str, str], dict[str, int]] = {}

    async def on_event(self, event: AgentEvent, session: Session) -> None:
        key = id(session)
        run = self._runs.get(key)

        if isinstance(event, IterationStart):
            if run is not None:

                self._close_iteration(run)
                self._flush_traces()
            else:
                run = self._open_run(event.author, session)
                self._runs[key] = run
            run["iterations"] = max(run["iterations"], event.iteration)

            if getattr(event, "chat_turn", True):

                if not run.get("_trace_degraded"):
                    run["iter_cm"], run["iter_span"] = self._start_span(
                        f"agent.iteration/{event.author}/{event.iteration}",
                        parent_span=run.get("root_span"),
                        span_type="CHAT_MODEL",
                        attributes={
                            "mlflow.message.format": "openai",
                            "agent.author": event.author,
                        },
                    )

                    if getattr(run["iter_span"], "trace_id", None) == "MLFLOW_NO_OP_SPAN_TRACE_ID":
                        run["_trace_degraded"] = True
                        run["root_span"] = run["iter_span"]

                    self._set_chat_tools(run["iter_span"], session)

            session.state["_mlflow_active_span"] = run.get("iter_span") or run.get(
                "root_span"
            )
            logger.debug(
                "_mlflow_active_span published | author={} iter={}",
                event.author,
                event.iteration,
            )

        elif isinstance(event, Usage):
            if run is None:
                return
            target = run.get("iter_span") or run.get("root_span")
            if target is not None:
                try:
                    target.set_attributes(
                        {
                            "llm.prompt_tokens": event.prompt_tokens,
                            "llm.completion_tokens": event.completion_tokens,
                            "llm.reasoning_tokens": event.reasoning_tokens,
                            "llm.cached_tokens": event.cached_tokens,
                        }
                    )
                    if event.model:
                        target.set_attribute("llm.model", event.model)

                    turn_span_has_usage = bool(
                        session.state.pop("_mlflow_turn_span_has_token_usage", False)
                    )
                    if (
                        _CHAT_USAGE_KEY
                        and not MLflowObserver._autolog_called
                        and not turn_span_has_usage
                    ):
                        usage_payload = {
                            _TOK_IN: event.prompt_tokens,
                            _TOK_OUT: event.completion_tokens,
                            _TOK_TOTAL: event.prompt_tokens
                            + event.completion_tokens,
                        }
                        if event.cached_tokens:
                            usage_payload[_TOK_CACHE_READ] = event.cached_tokens
                        target.set_attribute(_CHAT_USAGE_KEY, usage_payload)
                except Exception:
                    pass
            run["prompt_tokens"] += event.prompt_tokens
            run["completion_tokens"] += event.completion_tokens
            run["reasoning_tokens"] += event.reasoning_tokens
            run["cached_tokens"] += event.cached_tokens

            if event.model and not run.get("model"):
                run["model"] = event.model

            slot = self.breakdown.setdefault(
                (event.author, event.model or "unknown"),
                {"prompt": 0, "completion": 0, "reasoning": 0, "cached": 0, "turns": 0},
            )
            slot["prompt"] += event.prompt_tokens
            slot["completion"] += event.completion_tokens
            slot["reasoning"] += event.reasoning_tokens
            slot["cached"] += event.cached_tokens
            slot["turns"] += 1

        elif isinstance(event, ToolCall):
            if run is None:
                return

            parent = run.get("iter_span") or run.get("root_span")
            if not run.get("_trace_degraded"):
                try:
                    cm, span = self._start_span(
                        f"tool/{event.name}",
                        parent_span=parent,
                        span_type=_SPAN_TOOL,
                    )

                    span.set_inputs(event.arguments)
                    span.set_attribute("tool.call_id", event.call_id)
                    if _FUNCTION_NAME_KEY:
                        span.set_attribute(_FUNCTION_NAME_KEY, event.name)
                    run["tool_cms"][event.call_id] = cm
                    run["tool_spans"][event.call_id] = span
                    run["tool_calls"] += 1
                except Exception:
                    pass

            run["messages"].append(
                {
                    "role": "tool_call",
                    "call_id": event.call_id,
                    "name": event.name,
                    "arguments": event.arguments,
                }
            )

        elif isinstance(event, ToolResult):
            if run is None:
                return
            span = run["tool_spans"].pop(event.call_id, None)
            cm = run["tool_cms"].pop(event.call_id, None)
            if span is not None:
                try:

                    span.set_outputs(str(event.response))
                    if event.is_error:
                        span.set_status(_SPAN_ERROR)
                except Exception:
                    pass
            self._end_span(cm, span)
            logger.debug(
                "tool span closed | tool={} call_id={} is_error={}",
                event.name,
                event.call_id,
                event.is_error,
            )
            if event.is_error:
                run["tool_failures"] += 1
            run["messages"].append(
                {
                    "role": "tool_result",
                    "call_id": event.call_id,
                    "name": event.name,
                    "response": str(event.response),
                    "is_error": event.is_error,
                }
            )

        elif isinstance(event, AssistantMessage):
            if run is not None:
                msg: dict[str, Any] = {
                    "role": "assistant",
                    "text": event.text,
                }
                if event.tool_calls:
                    msg["tool_calls"] = [
                        {
                            "call_id": tc.call_id,
                            "name": tc.name,
                            "arguments": tc.arguments,
                        }
                        for tc in event.tool_calls
                    ]
                if event.reasoning:
                    msg["reasoning"] = event.reasoning
                run["messages"].append(msg)

                iter_span = run.get("iter_span")
                if iter_span is not None:
                    try:

                        history = self._system_message(session) + [
                            m
                            for m in session.messages[:-1]
                            if isinstance(m.get("content"), str)
                        ]
                        if event.reasoning:

                            history = history + [
                                {
                                    "role": "assistant",
                                    "reasoning": event.reasoning,
                                }
                            ]

                        model = self._model_label(session)
                        inputs: dict[str, Any] = {"messages": history}
                        if model:
                            inputs["model"] = model
                        iter_span.set_inputs(inputs)

                        answer: dict[str, Any] = {
                            "role": "assistant",
                            "content": event.text or "",
                        }
                        if event.tool_calls:
                            answer["tool_calls"] = [
                                {
                                    "id": tc.call_id,
                                    "type": "function",
                                    "function": {
                                        "name": tc.name,
                                        "arguments": json.dumps(tc.arguments),
                                    },
                                }
                                for tc in event.tool_calls
                            ]
                        outputs: dict[str, Any] = {
                            "choices": [
                                {
                                    "index": 0,
                                    "message": answer,
                                    "finish_reason": "tool_calls"
                                    if event.tool_calls
                                    else "stop",
                                }
                            ]
                        }
                        if model:
                            outputs["model"] = model
                        iter_span.set_outputs(outputs)
                    except Exception:
                        pass

        elif isinstance(event, Final):
            if run is None:
                return

            model = run.get("model") or "unknown"
            slot = self.breakdown.setdefault(
                (event.author, model),
                {
                    "prompt": 0,
                    "completion": 0,
                    "reasoning": 0,
                    "cached": 0,
                    "turns": 0,
                    "runs": 0,
                },
            )
            slot["runs"] = slot.get("runs", 0) + 1
            session.state["_mlflow_active_span"] = None
            logger.debug(
                "_mlflow_active_span cleared | author={}",
                event.author,
            )
            self._close_run(run, event)
            self._runs.pop(key, None)

    def _open_run(self, author: str, session: Session) -> dict[str, Any]:


        _caller_run_id = session.state.get("_mlflow_parent_run_id")
        _caller = (
            self._run_by_mlflow_id.get(_caller_run_id) if _caller_run_id else None
        )
        span_name = f"agent.run/{author}"

        if _caller is not None:
            loop_ep = session.state.get("_loop_iteration")
            if loop_ep is not None:
                span_name = f"{span_name}/ep{loop_ep}"
        root_cm, live_root = self._start_span(
            span_name,
            parent_span=(_caller.get("iter_span") or _caller.get("root_span")) if _caller else None,
            span_type=_SPAN_AGENT,
        )
        _root_is_noop = getattr(live_root, "trace_id", None) == "MLFLOW_NO_OP_SPAN_TRACE_ID"
        parent_kind = (
            "iter_span" if (_caller and _caller.get("iter_span")) else
            "root_span" if _caller else
            "none"
        )
        logger.info(
            "run opened | author={} parent={} new_trace={} session={} degraded={}",
            author,
            parent_kind,
            bool(session.state.get("_mlflow_new_trace")),
            session.state.get("session_id"),
            _root_is_noop,
        )
        live_root.set_attribute("agent.author", author)

        try:
            model = self._model_label(session)
            is_loop = session.state.get("_is_loop_agent", False)
            if model and not is_loop:

                msgs = [
                    m for m in session.messages if isinstance(m.get("content"), str)
                ]
                root_inputs: dict[str, Any] = {
                    "messages": self._system_message(session) + msgs,
                    "model": model,
                }
            else:

                prompt = session.state.get("_prompt")
                root_inputs = (
                    {"agent": author, "prompt": prompt}
                    if isinstance(prompt, str) and prompt
                    else {"agent": author}
                )
            live_root.set_inputs(root_inputs)
        except Exception:
            pass

        self._set_chat_tools(live_root, session)

        trace_id = getattr(live_root, "trace_id", None)
        span_id = getattr(live_root, "span_id", None)
        if trace_id is not None:
            session.trace_id = trace_id
        if span_id is not None:
            session.span_id = span_id

        sid = session.state.get("session_id")
        if sid:

            stamped = False
            if trace_id is not None:
                try:
                    from mlflow.tracing.trace_manager import InMemoryTraceManager

                    InMemoryTraceManager.get_instance().set_trace_metadata(
                        trace_id, "mlflow.trace.session", str(sid)
                    )
                    stamped = True
                except Exception:
                    pass
            if not stamped:
                try:
                    self._mlflow.update_current_trace(
                        metadata={"mlflow.trace.session": str(sid)}
                    )
                except Exception:
                    pass

        parent_run_id = session.state.get("_mlflow_parent_run_id")
        experiment_id = self._experiment_id
        if parent_run_id is None:
            active = self._mlflow.active_run()
            if active is not None:
                parent_run_id = active.info.run_id
                if experiment_id is None:
                    experiment_id = active.info.experiment_id
        if parent_run_id is None:

            parent_run_id = self._parent_run_id

        tags = {"agent.author": author, "mlflow.trace.trace_id": trace_id or ""}
        if parent_run_id:
            tags["mlflow.parentRunId"] = parent_run_id
        mrun = self._client.create_run(
            experiment_id=experiment_id or "0",
            run_name=f"agent.run/{author}",
            tags=tags,
        )
        run_id = mrun.info.run_id

        run_parent_id = parent_run_id

        session.state["_mlflow_parent_run_id"] = run_id
        run = {
            "root_cm": root_cm,
            "root_span": live_root,
            "iter_cm": None,
            "iter_span": None,
            "tool_cms": {},
            "tool_spans": {},
            "prompt_tokens": 0,
            "completion_tokens": 0,
            "reasoning_tokens": 0,
            "cached_tokens": 0,
            "model": None,
            "_trace_degraded": _root_is_noop,
            "iterations": 0,
            "tool_calls": 0,
            "tool_failures": 0,
            "mrun": mrun,
            "run_id": run_id,
            "parent_run_id": run_parent_id,
            "messages": [],
        }

        self._run_by_mlflow_id[run_id] = run
        return run

    def _start_span(
        self, name: str, *, parent_span: Any = None, **kwargs: Any
    ) -> tuple[Any, Any]:

        start_no_ctx = getattr(self._mlflow, "start_span_no_context", None)
        if start_no_ctx is None:

            cm = self._mlflow.start_span(name, **kwargs)
            return cm, cm.__enter__()

        if parent_span is None and self._experiment_id is not None:
            kwargs.setdefault("experiment_id", self._experiment_id)
        span = start_no_ctx(name, parent_span=parent_span, **kwargs)

        if getattr(span, "trace_id", None) == "MLFLOW_NO_OP_SPAN_TRACE_ID":
            parent_info = ""
            if parent_span is not None:
                ptid = getattr(parent_span, "trace_id", None)
                if ptid and ptid != "MLFLOW_NO_OP_SPAN_TRACE_ID":
                    parent_info = f" parent_trace={ptid}"
            logger.warning(
                "MLflow returned NoOpSpan for {}{} — the trace likely expired "
                "from the in-memory cache (TTL). Increase "
                "MLFLOW_TRACE_BUFFER_TTL_SECONDS or set "
                "MLFLOW_TRACE_TIMEOUT_SECONDS for long-running agents. "
                "Spans under this trace will be no-ops.",
                name,
                parent_info,
            )
        return None, span

    def _set_chat_tools(self, span: Any, session: Session) -> None:

        tools = session.state.get("_tool_schemas")
        if not tools:
            return
        try:
            from mlflow.tracing import set_span_chat_tools

            set_span_chat_tools(span, tools)
        except Exception:
            pass

    @staticmethod
    def _model_label(session: Session) -> str | None:

        model = session.state.get("_model")
        if isinstance(model, str) and model:
            return model
        return None

    @staticmethod
    def _system_message(session: Session) -> list[dict[str, Any]]:

        system = session.state.get("_system_prompt")
        if isinstance(system, str) and system:
            return [{"role": "system", "content": system}]
        return []

    @staticmethod
    def _end_span(cm: Any, span: Any = None) -> None:

        if cm is not None:
            try:
                cm.__exit__(None, None, None)
                return
            except Exception:
                logger.debug(
                    "span __exit__ failed (cross-task context), falling back to span.end()"
                )
        if span is not None:
            try:
                span.end()
            except Exception:
                logger.warning("span.end() failed, span may have leaked")

    def _close_iteration(self, run: dict[str, Any]) -> None:

        if run.get("iter_span") is not None:
            self._end_span(run.get("iter_cm"), run["iter_span"])
            run["iter_cm"] = None
            run["iter_span"] = None

    def _flush_traces(self) -> None:

        flush = getattr(self._mlflow, "flush_trace_async_logging", None)
        if flush is None:
            return
        try:
            flush()
        except Exception:
            pass

    def _close_run(self, run: dict[str, Any], final: Final) -> None:

        self._close_iteration(run)

        for call_id, cm in run["tool_cms"].items():
            self._end_span(cm, run["tool_spans"].get(call_id))
        run["tool_cms"].clear()
        run["tool_spans"].clear()

        parent = self._run_by_mlflow_id.get(run.get("parent_run_id"))
        if parent is not None and parent is not run:
            parent["prompt_tokens"] += run["prompt_tokens"]
            parent["completion_tokens"] += run["completion_tokens"]
            parent["reasoning_tokens"] += run["reasoning_tokens"]
            parent["cached_tokens"] += run["cached_tokens"]
            if not parent.get("model") and run.get("model"):
                parent["model"] = run["model"]
        self._run_by_mlflow_id.pop(run.get("run_id"), None)

        root = run["root_span"]
        try:
            root.set_attributes(
                {
                    "llm.prompt_tokens.total": run["prompt_tokens"],
                    "llm.completion_tokens.total": run["completion_tokens"],
                    "llm.cached_tokens.total": run["cached_tokens"],
                    "llm.total_tokens": run["prompt_tokens"] + run["completion_tokens"],
                    "agent.iterations": run["iterations"],
                    "agent.tool_calls": run["tool_calls"],
                    "agent.tool_failures": run["tool_failures"],
                }
            )

            if _CHAT_USAGE_KEY:
                root_usage = {
                    _TOK_IN: run["prompt_tokens"],
                    _TOK_OUT: run["completion_tokens"],
                    _TOK_TOTAL: run["prompt_tokens"] + run["completion_tokens"],
                }
                if run["cached_tokens"]:
                    root_usage[_TOK_CACHE_READ] = run["cached_tokens"]
                root.set_attribute(_CHAT_USAGE_KEY, root_usage)

            root_outputs: dict[str, Any] = {
                "choices": [
                    {
                        "index": 0,
                        "message": {
                            "role": "assistant",
                            "content": (final.text if final.text else ""),
                        },
                        "finish_reason": "stop",
                    }
                ]
            }

            if run.get("model"):
                root_outputs["model"] = run["model"]
            root.set_outputs(root_outputs)
            if final.is_error:
                root.set_status(_SPAN_ERROR)
        except Exception:
            pass
        self._end_span(run.get("root_cm"), run.get("root_span"))

        run_id = run["run_id"]
        try:
            metrics = {
                "llm.prompt_tokens": run["prompt_tokens"],
                "llm.completion_tokens": run["completion_tokens"],
                "llm.reasoning_tokens": run["reasoning_tokens"],
                "llm.cached_tokens": run["cached_tokens"],
                "llm.total_tokens": run["prompt_tokens"] + run["completion_tokens"],
                "agent.iterations": run["iterations"],
                "agent.tool_calls": run["tool_calls"],
                "agent.tool_failures": run["tool_failures"],
            }
            for name, value in metrics.items():
                self._client.log_metric(run_id, name, value)

            if run.get("model"):
                self._client.set_tag(run_id, "agent.model", run["model"])
            self._client.set_tag(
                run_id, "llm.cached_tokens", str(run["cached_tokens"])
            )
            if final.text:
                self._client.set_tag(run_id, "agent.final", final.text)
            if final.is_error:
                self._client.set_tag(run_id, "agent.error", final.error_kind or "true")

            if self._log_chat_artifact and run["messages"]:
                import tempfile

                with tempfile.NamedTemporaryFile(
                    mode="w", suffix=".json", delete=False, prefix="chat_"
                ) as f:
                    json.dump(run["messages"], f, indent=2, default=str)
                self._client.log_artifact(run_id, f.name, artifact_path="chat_history")
                Path(f.name).unlink(missing_ok=True)
        except Exception:
            pass
        finally:
            try:
                self._client.set_terminated(
                    run_id, status="FAILED" if final.is_error else "FINISHED"
                )
            except Exception:
                pass

        self._flush_traces()

    def dump(
        self,
        path: "str | Path",
        *,
        run_id: str | None = None,
        agents: int | None = None,
        episodes: int | None = None,
    ) -> "Path | None":

        return write_token_report(
            self.breakdown, path, run_id=run_id, agents=agents, episodes=episodes
        )

try:
    from mlflow.entities import SpanType as _SpanType

    _SPAN_AGENT = _SpanType.AGENT
    _SPAN_TOOL = _SpanType.TOOL
    _SPAN_ERROR = "ERROR"
except ImportError:
    _SPAN_AGENT = "AGENT"
    _SPAN_TOOL = "TOOL"
    _SPAN_ERROR = "ERROR"

try:
    from mlflow.tracing.constant import SpanAttributeKey as _SpanAttributeKey
    from mlflow.tracing.constant import TokenUsageKey as _TokenUsageKey

    _CHAT_USAGE_KEY: str | None = _SpanAttributeKey.CHAT_USAGE
    _FUNCTION_NAME_KEY: str | None = _SpanAttributeKey.FUNCTION_NAME
    _TOK_IN = _TokenUsageKey.INPUT_TOKENS
    _TOK_OUT = _TokenUsageKey.OUTPUT_TOKENS
    _TOK_TOTAL = _TokenUsageKey.TOTAL_TOKENS
    _TOK_CACHE_READ = _TokenUsageKey.CACHE_READ_INPUT_TOKENS
    _TOK_CACHE_WRITE = _TokenUsageKey.CACHE_CREATION_INPUT_TOKENS
except ImportError:
    _CHAT_USAGE_KEY = None
    _FUNCTION_NAME_KEY = None
    _TOK_IN, _TOK_OUT, _TOK_TOTAL = "input_tokens", "output_tokens", "total_tokens"
    _TOK_CACHE_READ, _TOK_CACHE_WRITE = "cache_read_input_tokens", "cache_creation_input_tokens"

class RunJsonObserver(Observer):


    def __init__(self, log_dir: str | Path = ".miniformalizer/logs") -> None:
        self._log_dir = Path(log_dir)
        self._run: dict[str, Any] | None = None

    async def on_event(self, event: AgentEvent, session: Session) -> None:
        if isinstance(event, IterationStart):
            if (
                event.iteration == 1
                and self._run is not None
                and self._run.get("agent") == event.author
            ):
                self._run["duration_s"] = round(time.time() - self._start, 2)
                if (
                    self._run.get("error") is None
                    and self._run.get("final_text") is None
                ):
                    self._run["error"] = "no final event"
                self._finalize_tool_stats()
                self._write()
            if self._run is None:
                self._run = {
                    "agent": event.author,
                    "timestamp": datetime.now(timezone.utc).isoformat(),
                    "trace_id": session.trace_id,
                    "turns": 0,
                    "tokens": {
                        "prompt": 0,
                        "completion": 0,
                        "cached": 0,
                        "total": 0,
                        "last_ctx": 0,
                    },
                    "tool_calls": {
                        "total": 0,
                        "failures": 0,
                        "fail_rate": 0.0,
                        "by_name": {},
                    },
                    "messages": [],
                    "final_text": None,
                    "error": None,
                }
                self._start = time.time()
            self._run["turns"] = max(self._run["turns"], event.iteration)

        elif isinstance(event, AssistantMessage) and self._run is not None:
            msg_rec: dict = {
                "role": "assistant",
                "content": event.text,
                "tool_calls": [
                    {"call_id": tc.call_id, "name": tc.name, "arguments": tc.arguments}
                    for tc in event.tool_calls
                ],
            }
            if event.reasoning:
                msg_rec["reasoning"] = event.reasoning
            self._run["messages"].append(msg_rec)

        elif isinstance(event, Usage) and self._run is not None:
            self._run["tokens"]["prompt"] += event.prompt_tokens
            self._run["tokens"]["completion"] += event.completion_tokens
            self._run["tokens"]["cached"] += event.cached_tokens
            self._run["tokens"]["total"] += (
                event.prompt_tokens + event.completion_tokens
            )
            self._run["tokens"]["last_ctx"] = event.prompt_tokens

        elif isinstance(event, ToolCall) and self._run is not None:
            tc = self._run["tool_calls"]
            tc["total"] += 1
            stats = tc["by_name"].setdefault(
                event.name, {"count": 0, "failures": 0, "fail_rate": 0.0}
            )
            stats["count"] += 1
            self._run["messages"].append(
                {
                    "role": "tool_call",
                    "call_id": event.call_id,
                    "name": event.name,
                    "arguments": event.arguments,
                }
            )

        elif isinstance(event, ToolResult) and self._run is not None:
            if event.is_error:
                tc = self._run["tool_calls"]
                tc["failures"] += 1
                stats = tc["by_name"].setdefault(
                    event.name, {"count": 0, "failures": 0, "fail_rate": 0.0}
                )
                stats["failures"] += 1
            self._run["messages"].append(
                {
                    "role": "tool_result",
                    "call_id": event.call_id,
                    "name": event.name,
                    "response": event.response,
                    "is_error": event.is_error,
                }
            )

        elif isinstance(event, Final) and self._run is not None:
            self._run["duration_s"] = round(time.time() - self._start, 2)
            self._run["final_text"] = event.text
            if event.text and event.text.startswith("(error:"):
                self._run["error"] = event.text
            self._finalize_tool_stats()
            self._write()

    def _finalize_tool_stats(self) -> None:
        assert self._run is not None
        tc = self._run["tool_calls"]
        tc["fail_rate"] = round(tc["failures"] / tc["total"], 3) if tc["total"] else 0.0
        for stats in tc["by_name"].values():
            stats["fail_rate"] = (
                round(stats["failures"] / stats["count"], 3) if stats["count"] else 0.0
            )

    def _write(self) -> None:
        assert self._run is not None
        ts = datetime.now().strftime("%Y%m%dT%H%M%S")
        name = self._run["agent"].replace("/", "_")
        agent_dir = self._log_dir / name
        agent_dir.mkdir(parents=True, exist_ok=True)
        path = agent_dir / f"{ts}.json"
        with open(path, "w") as f:
            json.dump(self._run, f, indent=2, default=str)
        self._run = None

def maybe_create_mlflow_observer(
    *,
    experiment_name: str = "nexus",
    tracking_uri: str | None = None,
    parent_run_id: str | None = None,
) -> "MLflowObserver | None":

    try:
        import mlflow as _mlflow
    except ImportError:
        return None
    try:
        if tracking_uri:
            _mlflow.set_tracking_uri(tracking_uri)
        _mlflow.set_experiment(experiment_name)
    except Exception:
        pass
    _ensure_mlflow_run_scope()
    return MLflowObserver(
        experiment_name=experiment_name,
        parent_run_id=parent_run_id,
    )

def maybe_create_project_mlflow_observer(
    project_dir: str | Path,
    *,
    experiment_name: str = "miniformalizer",
    parent_run_id: str | None = None,
) -> "MLflowObserver | None":

    project = Path(project_dir).resolve()
    return maybe_create_mlflow_observer(
        experiment_name=experiment_name,
        tracking_uri=f"sqlite:///{project / '.miniformalizer' / 'mlruns' / 'mlflow.db'}",
        parent_run_id=parent_run_id,
    )

_mlflow_scope_registered = False

def _ensure_mlflow_run_scope() -> None:

    global _mlflow_scope_registered
    if _mlflow_scope_registered:
        return
    _mlflow_scope_registered = True
    register_run_scope(_mlflow_run_scope)

def _mlflow_run_scope(session: Session) -> Any:

    import contextlib

    sid = session.state.get("session_id")
    if not sid:
        return contextlib.nullcontext()
    try:
        import mlflow
    except ImportError:
        return contextlib.nullcontext()
    return mlflow.tracing.context(session_id=sid)

__all__ = [
    "Observer",
    "CompositeObserver",
    "JsonlObserver",
    "MLflowObserver",
    "RunJsonObserver",
    "maybe_create_mlflow_observer",
    "maybe_create_project_mlflow_observer",
]
