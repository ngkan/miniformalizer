from __future__ import annotations

import asyncio
import json
import time
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Literal

from .agent import BaseAgent, Final
from .tool import Tool, ToolList
from .tool.tool_registry import make_tool

AgentStatus = Literal["running", "done", "failed", "cancelled"]

@dataclass
class AgentHandle:


    id: str
    name: str
    status: AgentStatus = "running"
    started_at: float = field(default_factory=time.monotonic)
    task: asyncio.Task | None = field(default=None, repr=False)
    _final: Final | None = field(default=None, repr=False)

    @property
    def uptime(self) -> float:

        if self.status == "running":
            return time.monotonic() - self.started_at
        return 0.0

    @property
    def final(self) -> Final | None:

        return self._final

    def cancel(self) -> None:

        if self.task is not None and not self.task.done():
            self.task.cancel()

    def summary(self) -> dict:
        return {
            "id": self.id,
            "name": self.name,
            "status": self.status,
            "uptime": round(self.uptime, 1),
        }

class Harness:


    def __init__(self, agents: dict[str, BaseAgent] | None = None) -> None:
        self._agents: dict[str, BaseAgent] = dict(agents or {})
        self._handles: dict[str, AgentHandle] = {}
        self._started_at: float | None = None

    def register(self, name: str, agent: BaseAgent) -> None:

        self._agents[name] = agent

    @property
    def agent_names(self) -> list[str]:
        return sorted(self._agents)

    def spawn(
        self,
        agent_name: str,
        prompt: str,
        *,
        session_kwargs: dict | None = None,
    ) -> AgentHandle:

        agent = self._agents.get(agent_name)
        if agent is None:
            raise KeyError(
                f"Unknown agent {agent_name!r}. Available: {self.agent_names}"
            )

        if self._started_at is None:
            self._started_at = time.monotonic()

        handle = AgentHandle(
            id=uuid.uuid4().hex[:8],
            name=agent_name,
        )

        async def _drain() -> None:
            try:
                async for event in agent.run(prompt, session_kwargs=session_kwargs):
                    if isinstance(event, Final):
                        handle._final = event
                        handle.status = (
                            "failed" if event.is_error else "done"
                        )
            except asyncio.CancelledError:
                handle.status = "cancelled"
            except Exception:
                handle.status = "failed"
            finally:

                if handle.status == "running":
                    handle.status = "done"

        handle.task = asyncio.create_task(_drain())
        self._handles[handle.id] = handle
        return handle

    def list_agents(self) -> list[AgentHandle]:

        return list(reversed(self._handles.values()))

    def get(self, agent_id: str) -> AgentHandle | None:

        return self._handles.get(agent_id)

    def stop(self, agent_id: str) -> bool:

        handle = self._handles.get(agent_id)
        if handle is None:
            return False
        handle.cancel()
        return True

    def stop_all(self) -> int:

        count = 0
        for h in self._handles.values():
            if h.status == "running":
                h.cancel()
                count += 1
        return count

    @property
    def running(self) -> list[AgentHandle]:
        return [h for h in self._handles.values() if h.status == "running"]

    @property
    def uptime(self) -> float:
        if self._started_at is None:
            return 0.0
        return time.monotonic() - self._started_at

class HarnessToolset:


    def __init__(
        self,
        harness: Harness,
        *,
        additional_tools: list[Callable[..., Any] | Tool] | None = None,
    ) -> None:
        self._harness = harness
        self._extra: list[Tool] = [
            t if isinstance(t, Tool) else make_tool(t)
            for t in (additional_tools or [])
        ]
        self._made: list[Tool] | None = None

    async def list_tools(self) -> list[Tool]:
        if self._made is not None:
            return self._made

        h = self._harness

        async def harness_spawn(agent_name: str, prompt: str) -> str:

            if agent_name not in h._agents:
                avail = ", ".join(h.agent_names)
                return f"Unknown agent {agent_name!r}. Available: {avail}"
            try:
                handle = h.spawn(agent_name, prompt)
            except Exception as exc:
                return f"Error spawning {agent_name}: {exc}"
            return f"Spawned {agent_name!r} (id={handle.id})."

        async def harness_status() -> str:

            entries = [h.summary() for h in h.list_agents()]
            if not entries:
                available = ", ".join(h.agent_names)
                return (
                    f"No agents have been spawned yet. "
                    f"Available types: {available or '(none registered)'}"
                )
            return json.dumps(entries, indent=2)

        async def harness_stop(agent_id: str) -> str:

            ok = h.stop(agent_id)
            if ok:
                return f"Agent {agent_id!r} cancelled."
            known = ", ".join(handle.id for handle in h.list_agents()) or "(none)"
            return f"Unknown agent id {agent_id!r}. Known ids: {known}"

        async def harness_stop_all() -> str:

            n = h.stop_all()
            return f"{n} agent(s) cancelled."

        self._made = [
            make_tool(harness_spawn),
            make_tool(harness_status),
            make_tool(harness_stop),
            make_tool(harness_stop_all),
        ] + self._extra
        return self._made

    async def aclose(self) -> None:
        pass
