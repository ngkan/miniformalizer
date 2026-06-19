from __future__ import annotations

import json
import time
from dataclasses import asdict
from pathlib import Path
from typing import Any, Optional

from . import prompts
from miniformalizer.utils.project import Project, load_project, preflight
from miniformalizer.tasks import FileLock, Registry, Task, WorkQueue
from .spawn import DEFAULT_AGENT, agent_names, spawn

_WORKFLOWS = ("prove", "autoprove", "loop_prove", "formalize", "autoformalize", "latex_formalize")
_TERMINAL = ("complete", "failed", "cancelled")

class OrchestratorError(Exception):
    pass

class Orchestrator:


    def __init__(self, project: Project, registry: Registry) -> None:
        self.project = project
        self.registry = registry
        self._queue: Optional[WorkQueue] = None
        self._file_lock = FileLock(project_root=project.root)

    @classmethod
    def open(cls, start_dir: Optional[Path] = None) -> "Orchestrator":
        project = load_project(start_dir or Path.cwd())
        registry = Registry(project.state_path)
        registry.load_if_exists()
        return cls(project, registry)

    @property
    def queue(self) -> WorkQueue:
        if self._queue is None:
            self._queue = WorkQueue(project_root=self.project.root)
        return self._queue

    def project_info(self) -> dict:
        return {
            "name": self.project.name,
            "root": str(self.project.root),
            "lean_root": str(self.project.lean_root),
            "source_doc": str(self.project.source_doc) if self.project.source_doc else None,
            "skills_dir": str(self.project.skills_dir),
            "default_agent": self.project.agent,
        }

    def list_agents(self) -> list[str]:
        return agent_names()

    def enqueue_targets(
        self,
        targets: list[str],
        *,
        workflow: str,
        agent: Optional[str] = None,
        source: Optional[str] = None,
        out: Optional[str] = None,
    ) -> dict:

        if workflow not in _WORKFLOWS:
            raise OrchestratorError(
                f"unknown workflow {workflow!r}; expected one of {list(_WORKFLOWS)}"
            )
        if not targets:
            raise OrchestratorError("targets list is empty")
        if workflow == "autoformalize" and not source:
            raise OrchestratorError("autoformalize requires `source`")

        payload: dict[str, Any] = {
            "workflow": workflow,
            "agent": agent,
            "source": source,
            "out": out,
        }
        items = [self.queue.enqueue(t, payload=payload) for t in targets]
        return {
            "enqueued": len(items),
            "item_ids": [i.id for i in items],
            "queue": self.queue.counts(),
        }

    def queue_status(self) -> dict:

        return self.queue.counts()

    def queue_list(self, *, status: Optional[str] = None) -> list[dict]:

        return [_item_dict(i) for i in self.queue.list(status=status)]

    def spawn_workers(
        self,
        n: int = 1,
        *,
        workflow: Optional[str] = None,
        agent: Optional[str] = None,
    ) -> list[dict]:

        if n < 1 or n > 32:
            raise OrchestratorError("n must be between 1 and 32")

        try:
            preflight(self.project)
        except RuntimeError as exc:
            raise OrchestratorError(f"preflight failed: {exc}") from exc

        results = []
        for _ in range(n):
            task = self.registry.new("queue_worker", f"queue@{self.project.name}")
            agent_name = agent or self.project.agent or DEFAULT_AGENT
            self.registry.update(task.id, agent=agent_name)
            extra = self.project.agent_config(agent_name)

            prompt = _queue_worker_prompt(
                queue_path=str(self.queue.path),
                project_name=self.project.name,
                workflow=workflow,
            )
            spawn(task, self.registry, prompt,
                  agent_name=agent_name, extra=extra)
            results.append(_task_dict(self.registry.get(task.id) or task))
        return results

    def spawn_task(
        self,
        workflow: str,
        target: str,
        *,
        agent: Optional[str] = None,
        source: Optional[str] = None,
        out: Optional[str] = None,
    ) -> dict:

        if workflow not in _WORKFLOWS:
            raise OrchestratorError(
                f"unknown workflow {workflow!r}; expected one of {list(_WORKFLOWS)}"
            )
        if not target:
            raise OrchestratorError("target is required")

        agent_name = agent or self.project.agent or DEFAULT_AGENT
        known = agent_names()
        if agent_name not in known:
            raise OrchestratorError(
                f"unknown agent {agent_name!r}; available: {', '.join(known)}"
            )

        if workflow == "autoformalize":
            if not source:
                raise OrchestratorError("autoformalize requires `source`")
            prompt = prompts.autoformalize(source, target, out or "Out.lean")
        else:
            prompt = getattr(prompts, workflow)(target)

        try:
            preflight(self.project)
        except RuntimeError as exc:
            raise OrchestratorError(f"preflight failed: {exc}") from exc

        task = self.registry.new(workflow, target)
        self.registry.update(task.id, agent=agent_name)
        extra = self.project.agent_config(agent_name)
        spawn(task, self.registry, prompt, agent_name=agent_name, extra=extra)
        return _task_dict(self.registry.get(task.id) or task)

    def formalize_latex(
        self,
        latex_path: str,
        *,
        out_dir: str = "Formalized",
        agent: Optional[str] = None,
    ) -> list[dict]:

        from pathlib import Path as _Path
        from miniformalizer.tools.latex_utils import parse_file

        src = _Path(latex_path)
        if not src.exists():
            raise OrchestratorError(f"LaTeX file not found: {latex_path}")

        statements = parse_file(src)
        if not statements:
            raise OrchestratorError(f"No formalizable statements found in {latex_path}")

        agent_name = agent or "statement_generator"
        known = agent_names()
        if agent_name not in known:
            raise OrchestratorError(
                f"unknown agent {agent_name!r}; available: {', '.join(known)}"
            )

        out_base = self.project.lean_root / out_dir
        results = []
        for stmt in statements:
            out_path = str(out_base / f"{stmt.identifier}.lean")
            prompt = prompts.latex_statement(
                kind=stmt.kind,
                body=stmt.plain_body,
                out_path=out_path,
                name=stmt.name or stmt.label or "",
            )
            task = self.registry.new("latex_formalize", stmt.identifier)
            self.registry.update(task.id, agent=agent_name)
            extra = {**self.project.agent_config(agent_name), "model": None}
            spawn(task, self.registry, prompt,
                  agent_name=agent_name, extra=extra)
            results.append(_task_dict(self.registry.get(task.id) or task))

        return results

    def get_task(self, task_id: str, *, events_tail: int = 20) -> dict:
        self._reload_if_stale()
        t = self.registry.get(task_id)
        if t is None:
            raise OrchestratorError(f"no such task: {task_id}")
        return _task_dict(t, events_tail=events_tail)

    def list_tasks(
        self,
        *,
        status: Optional[str] = None,
        workflow: Optional[str] = None,
    ) -> list[dict]:
        self._reload_if_stale()
        tasks = self.registry.list()
        if status:
            tasks = [t for t in tasks if t.status == status]
        if workflow:
            tasks = [t for t in tasks if t.workflow == workflow]
        return [_task_dict(t, events_tail=0) for t in tasks]

    def cancel_task(self, task_id: str) -> dict:
        ok = self.registry.cancel(task_id)
        t = self.registry.get(task_id)
        if t is None:
            raise OrchestratorError(f"no such task: {task_id}")
        return {"cancelled": ok, "task": _task_dict(t, events_tail=0)}

    def wait_for_task(
        self,
        task_id: str,
        *,
        timeout_s: float = 300.0,
        poll_interval_s: float = 1.0,
    ) -> dict:
        deadline = time.time() + max(0.0, timeout_s)
        while True:
            self._reload_if_stale()
            t = self.registry.get(task_id)
            if t is None:
                raise OrchestratorError(f"no such task: {task_id}")
            if t.status in _TERMINAL:
                return {"timed_out": False, "task": _task_dict(t)}
            if time.time() >= deadline:
                return {"timed_out": True, "task": _task_dict(t)}
            time.sleep(max(0.05, poll_interval_s))

    def task_events(self, task_id: str, *, since: int = 0, limit: int = 200) -> dict:
        self._reload_if_stale()
        t = self.registry.get(task_id)
        if t is None:
            raise OrchestratorError(f"no such task: {task_id}")
        since = max(0, since)
        end = min(len(t.events), since + max(1, limit))
        return {
            "task_id": task_id,
            "status": t.status,
            "status_detail": t.status_detail,
            "next_cursor": end,
            "events": t.events[since:end],
        }

    def counts(self) -> dict[str, int]:
        self._reload_if_stale()
        return self.registry.counts()

    def acquire_lock(
        self,
        path: str,
        *,
        owner_id: str,
        purpose: str = "",
        ttl_seconds: int = 1800,
    ) -> dict:
        return self._file_lock.acquire(path, owner_id=owner_id, purpose=purpose, ttl_seconds=ttl_seconds)

    def release_lock(self, path: str, *, owner_id: str) -> dict:
        return self._file_lock.release(path, owner_id=owner_id)

    def release_all_locks(self, *, owner_id: str) -> dict:
        return self._file_lock.release_all(owner_id=owner_id)

    def list_locks(self) -> list[dict]:
        return self._file_lock.list_locks()

    def describe_lock(self, path: str) -> dict:
        return self._file_lock.describe(path)

    def dispatch(self, name: str, args: Optional[dict] = None) -> Any:
        args = dict(args or {})
        handler = _DISPATCH.get(name)
        if handler is None:
            raise OrchestratorError(
                f"unknown tool {name!r}; available: {', '.join(sorted(_DISPATCH))}"
            )
        try:
            return handler(self, args)
        except TypeError as exc:
            raise OrchestratorError(f"bad arguments for {name}: {exc}") from exc

    def _reload_if_stale(self) -> None:
        try:
            mtime = self.project.state_path.stat().st_mtime
        except FileNotFoundError:
            return
        if mtime > getattr(self, "_last_mtime", 0.0):
            self.registry.load_if_exists()
            self._last_mtime = mtime

def _task_dict(task: Task, *, events_tail: int = 20) -> dict:
    d = asdict(task)
    if events_tail == 0:
        d["events"] = []
        d["events_total"] = len(task.events)
    elif events_tail > 0 and len(task.events) > events_tail:
        d["events"] = task.events[-events_tail:]
        d["events_total"] = len(task.events)
    else:
        d["events_total"] = len(task.events)
    return d

def _item_dict(item) -> dict:
    from dataclasses import asdict as _asdict
    return _asdict(item)

def _queue_worker_prompt(
    *,
    queue_path: str,
    project_name: str,
    workflow: Optional[str] = None,
) -> str:
    wf_hint = f" Use the `{workflow}` workflow." if workflow else ""
    return (
        f"You are a parallel proof worker for project '{project_name}'.\n"
        f"A work queue at '{queue_path}' contains proof targets.\n"
        f"Loop: claim the next pending item, run the appropriate lean4 workflow on it, "
        f"mark it complete or failed, then repeat until the queue is drained.{wf_hint}\n"
        f"Acquire a file lock before editing any Lean file; release it when done.\n"
        f"Stop when claim returns no item."
    )

_DISPATCH: dict[str, Any] = {

    "list_agents":        lambda h, a: h.list_agents(),
    "project_info":       lambda h, a: h.project_info(),

    "enqueue_targets":    lambda h, a: h.enqueue_targets(**a),
    "queue_status":       lambda h, a: h.queue_status(),
    "queue_list":         lambda h, a: h.queue_list(**a),
    "spawn_workers":      lambda h, a: h.spawn_workers(**a),

    "spawn_task":         lambda h, a: h.spawn_task(**a),
    "formalize_latex":    lambda h, a: h.formalize_latex(**a),

    "get_task":           lambda h, a: h.get_task(**a),
    "list_tasks":         lambda h, a: h.list_tasks(**a),
    "cancel_task":        lambda h, a: h.cancel_task(**a),
    "wait_for_task":      lambda h, a: h.wait_for_task(**a),
    "task_events":        lambda h, a: h.task_events(**a),
    "counts":             lambda h, a: h.counts(),

    "acquire_lock":       lambda h, a: h.acquire_lock(**a),
    "release_lock":       lambda h, a: h.release_lock(**a),
    "release_all_locks":  lambda h, a: h.release_all_locks(**a),
    "list_locks":         lambda h, a: h.list_locks(),
    "describe_lock":      lambda h, a: h.describe_lock(**a),
}

TOOL_SCHEMAS: list[dict] = [
    {
        "name": "list_agents",
        "description": (
            "List every registered ADK agent (prover, planner, fixer, reasoner, "
            "statement_generator). Call this first if unsure which agents are available."
        ),
        "input_schema": {"type": "object", "properties": {}, "required": []},
    },
    {
        "name": "project_info",
        "description": "Return the active project's name, root, Lean root, skills dir, and default agent.",
        "input_schema": {"type": "object", "properties": {}, "required": []},
    },

    {
        "name": "enqueue_targets",
        "description": (
            "Add a list of proof targets to the durable work queue. "
            "Each target becomes a pending WorkItem. "
            "After enqueuing, call spawn_workers to start parallel agents."
        ),
        "input_schema": {
            "type": "object",
            "properties": {
                "targets": {
                    "type": "array",
                    "items": {"type": "string"},
                    "description": "List of theorem names or informal claims.",
                },
                "workflow": {
                    "type": "string",
                    "enum": list(_WORKFLOWS),
                    "description": "Workflow every item will run.",
                },
                "agent": {"type": "string", "description": "Agent override for all items."},
                "source": {"type": "string", "description": "Source doc (autoformalize only)."},
                "out": {"type": "string", "description": "Output path (autoformalize only)."},
            },
            "required": ["targets", "workflow"],
        },
    },
    {
        "name": "queue_status",
        "description": "Return pending/in_progress/done/failed counts for the work queue.",
        "input_schema": {"type": "object", "properties": {}, "required": []},
    },
    {
        "name": "queue_list",
        "description": "List work queue items, optionally filtered by status.",
        "input_schema": {
            "type": "object",
            "properties": {
                "status": {
                    "type": "string",
                    "enum": ["pending", "in_progress", "done", "failed"],
                },
            },
            "required": [],
        },
    },
    {
        "name": "spawn_workers",
        "description": (
            "Spawn N parallel agents that each claim-and-run items from the work queue "
            "until it is drained. Returns one Task dict per worker. "
            "Use queue_status to monitor progress."
        ),
        "input_schema": {
            "type": "object",
            "properties": {
                "n": {
                    "type": "integer",
                    "minimum": 1,
                    "maximum": 32,
                    "default": 1,
                    "description": "Number of parallel worker agents to spawn.",
                },
                "workflow": {
                    "type": "string",
                    "enum": list(_WORKFLOWS),
                    "description": "Workflow hint passed to the worker prompt.",
                },
                "agent": {"type": "string", "description": "Agent override."},
            },
            "required": [],
        },
    },

    {
        "name": "spawn_task",
        "description": (
            "Spawn a single ADK agent for one target (no queue). "
            "Use enqueue_targets + spawn_workers for batch / parallel work."
        ),
        "input_schema": {
            "type": "object",
            "properties": {
                "workflow": {"type": "string", "enum": list(_WORKFLOWS)},
                "target": {"type": "string"},
                "agent": {"type": "string"},
                "source": {"type": "string"},
                "out": {"type": "string"},
            },
            "required": ["workflow", "target"],
        },
    },
    {
        "name": "formalize_latex",
        "description": "Parse a LaTeX file and spawn one statement_generator task per statement.",
        "input_schema": {
            "type": "object",
            "properties": {
                "latex_path": {"type": "string"},
                "out_dir": {"type": "string", "default": "Formalized"},
                "agent": {"type": "string"},
            },
            "required": ["latex_path"],
        },
    },

    {
        "name": "get_task",
        "description": "Fetch one task's current state with a tail of its event log.",
        "input_schema": {
            "type": "object",
            "properties": {
                "task_id": {"type": "string"},
                "events_tail": {"type": "integer", "minimum": 0, "default": 20},
            },
            "required": ["task_id"],
        },
    },
    {
        "name": "list_tasks",
        "description": "List all tasks, optionally filtered by status and/or workflow.",
        "input_schema": {
            "type": "object",
            "properties": {
                "status": {
                    "type": "string",
                    "enum": ["queued", "running", "complete", "failed", "cancelled"],
                },
                "workflow": {"type": "string", "enum": list(_WORKFLOWS)},
            },
            "required": [],
        },
    },
    {
        "name": "cancel_task",
        "description": "Request cancellation of a running task.",
        "input_schema": {
            "type": "object",
            "properties": {"task_id": {"type": "string"}},
            "required": ["task_id"],
        },
    },
    {
        "name": "wait_for_task",
        "description": "Block until the task reaches complete/failed/cancelled or timeout elapses.",
        "input_schema": {
            "type": "object",
            "properties": {
                "task_id": {"type": "string"},
                "timeout_s": {"type": "number", "minimum": 0, "default": 300},
                "poll_interval_s": {"type": "number", "minimum": 0.05, "default": 1.0},
            },
            "required": ["task_id"],
        },
    },
    {
        "name": "task_events",
        "description": (
            "Page through a task's event log. Pass `since` = previous "
            "`next_cursor` to get only new events."
        ),
        "input_schema": {
            "type": "object",
            "properties": {
                "task_id": {"type": "string"},
                "since": {"type": "integer", "minimum": 0, "default": 0},
                "limit": {"type": "integer", "minimum": 1, "default": 200},
            },
            "required": ["task_id"],
        },
    },
    {
        "name": "counts",
        "description": "Return a dict of task status → count across all tasks.",
        "input_schema": {"type": "object", "properties": {}, "required": []},
    },

    {
        "name": "acquire_lock",
        "description": (
            "Reserve a Lean file for exclusive editing. Returns {success, path, owner_id, expires_at}. "
            "If success=false the file is owned by another agent — pick a different queue item."
        ),
        "input_schema": {
            "type": "object",
            "properties": {
                "path": {"type": "string", "description": "Absolute or relative path to the Lean file."},
                "owner_id": {"type": "string", "description": "Your task_id or a unique agent id."},
                "purpose": {"type": "string"},
                "ttl_seconds": {"type": "integer", "minimum": 60, "default": 1800},
            },
            "required": ["path", "owner_id"],
        },
    },
    {
        "name": "release_lock",
        "description": "Release a file lock you own.",
        "input_schema": {
            "type": "object",
            "properties": {
                "path": {"type": "string"},
                "owner_id": {"type": "string"},
            },
            "required": ["path", "owner_id"],
        },
    },
    {
        "name": "release_all_locks",
        "description": "Release every lock held by owner_id (call on task completion or failure).",
        "input_schema": {
            "type": "object",
            "properties": {"owner_id": {"type": "string"}},
            "required": ["owner_id"],
        },
    },
    {
        "name": "list_locks",
        "description": "List all active file locks in the project.",
        "input_schema": {"type": "object", "properties": {}, "required": []},
    },
    {
        "name": "describe_lock",
        "description": "Describe the lock on a specific file, if any.",
        "input_schema": {
            "type": "object",
            "properties": {"path": {"type": "string"}},
            "required": ["path"],
        },
    },
]

def tool_schemas_json() -> str:
    return json.dumps(TOOL_SCHEMAS, indent=2)
