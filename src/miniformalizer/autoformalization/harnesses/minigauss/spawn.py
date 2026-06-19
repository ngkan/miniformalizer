from __future__ import annotations

import asyncio
import inspect
import threading
import time
from typing import Any, Callable

from loguru import logger

from .registry import (
    AGENTS,
    DEFAULT_AGENT,
    WORKFLOW_TO_AGENT,
    agent_names,
    get_builder,
    resolve_workflow,
)
from ....agent_sdk.events import AssistantMessage, Final, ToolCall, ToolResult
from ....agent_sdk.session import Session
from ....tasks import Registry, Task

__all__ = [
    "AGENTS",
    "DEFAULT_AGENT",
    "WORKFLOW_TO_AGENT",
    "agent_names",
    "build_agent",
    "lean_event_mapper",
    "spawn",
]

async def _run_agent_async(
    task: Task,
    registry: Registry,
    agent: Any,
    prompt: str,
    *,
    on_event: Callable[[Any, Task, Registry], None] | None = None,
    on_session_init: Callable[[Session, Task, Registry], None] | None = None,
) -> None:
    session = Session()
    if on_session_init is not None:
        on_session_init(session, task, registry)
    try:
        async for event in agent.run(prompt, session=session):
            if on_event is not None:
                on_event(event, task, registry)
            current = registry.get(task.id)
            if current and current.status == "cancelled":
                break
    finally:
        aclose = getattr(agent, "aclose", None)
        if aclose is not None:
            await aclose()

def _run_in_thread(
    task: Task,
    registry: Registry,
    agent: Any,
    prompt: str,
    *,
    on_event: Callable[[Any, Task, Registry], None] | None = None,
    on_session_init: Callable[[Session, Task, Registry], None] | None = None,
) -> None:
    registry.update(task.id, status="running", start_time=time.time())
    registry.log_history(task.id, "started")
    try:
        asyncio.run(
            _run_agent_async(
                task, registry, agent, prompt,
                on_event=on_event,
                on_session_init=on_session_init,
            )
        )
    except Exception as exc:
        logger.error(
            "agent crashed in spawned thread | task={} exc={}: {}",
            task.id, type(exc).__name__, exc,
        )
        registry.update(
            task.id,
            status="failed",
            error=f"agent crashed: {exc}",
            end_time=time.time(),
        )
        registry.log_history(task.id, "failed")
        return

    current = registry.get(task.id)
    if current and current.status not in ("cancelled", "failed", "complete"):
        registry.update(task.id, status="complete", end_time=time.time())
        registry.log_history(task.id, "completed")

def _core_spawn(
    task: Task,
    registry: Registry,
    agent: Any,
    prompt: str,
    *,
    on_event: Callable[[Any, Task, Registry], None] | None = None,
    on_session_init: Callable[[Session, Task, Registry], None] | None = None,
) -> threading.Thread:

    registry.update(task.id, progress="agent started")
    th = threading.Thread(
        target=_run_in_thread,
        args=(task, registry, agent, prompt),
        kwargs={"on_event": on_event, "on_session_init": on_session_init},
        daemon=True,
        name=f"worker-{task.id}",
    )
    th.start()
    return th

def lean_event_mapper(event: Any, task: Task, registry: Registry) -> None:

    try:
        if isinstance(event, ToolCall):
            registry.update(task.id, progress=f"tool: {event.name}")
            registry.append_event(task.id, f"tool: {event.name}")
            if any(k in event.name.lower() for k in ("lean", "lake", "lsp")):
                registry.update(task.id, status_detail="active")
        elif isinstance(event, ToolResult):
            content = str(event.response).lower()
            registry.append_event(task.id, f"result: {content[:160]}")
            if "goals accomplished" in content or "no errors" in content:
                registry.update(task.id, status_detail="verified")
            elif "sorry" in content:
                registry.update(task.id, status_detail="has sorry")
            elif "error" in content and "no errors" not in content:
                registry.update(task.id, status_detail="error")
        elif isinstance(event, (Final, AssistantMessage)):
            text = event.text
            if text:
                registry.update(task.id, progress=text[:120].replace("\n", " "))
                registry.append_event(task.id, f"response: {text[:160]}")
    except Exception:
        pass

def build_agent(name: str, *, extra: dict[str, Any] | None = None) -> Any:

    builder = get_builder(name)
    ex = extra or {}
    build_kwargs: dict = {"model": ex.get("model")}
    sig = inspect.signature(builder).parameters
    if "max_iterations" in sig and "max_iterations" in ex:
        build_kwargs["max_iterations"] = ex["max_iterations"]
    return builder(**build_kwargs)

def spawn(
    task: Task,
    registry: Registry,
    prompt: str,
    *,
    agent_name: str | None = None,
    extra: dict[str, Any] | None = None,
) -> threading.Thread:

    name = agent_name or resolve_workflow(task.workflow)

    try:
        agent = build_agent(name, extra=extra)
    except KeyError as exc:
        registry.update(
            task.id,
            status="failed",
            error=str(exc),
            end_time=time.time(),
        )
        registry.log_history(task.id, "failed")
        th = threading.Thread(target=lambda: None, daemon=True)
        th.start()
        return th

    registry.update(task.id, progress=f"agent: {name}")
    return _core_spawn(task, registry, agent, prompt, on_event=lean_event_mapper)
