from __future__ import annotations

from collections.abc import Callable
from pathlib import Path

from ...agent_sdk.agent import Agent, BuildPromptFn, LoopAgent, SummarizeFn
from ...agent_sdk.model_registry import build_llm
from ...agent_sdk.observers import Observer
from ...agent_sdk.session import ToolContext
from ...tools.file_tools import scoped_file_tools
from ...tools.shell_tools import scoped_bash

def done(message: str = "", tool_context: ToolContext | None = None) -> str:

    del message
    if tool_context is not None:
        tool_context.escalate = True
    return "`done` called."

def build_loop_agent(
    *,
    project_dir: Path,
    model_alias: str,
    instruction: str,
    extra_tools: list[Callable] | None = None,
    memory_path: Path | None,
    worker_name: str = "LoopWorker",
    loop_name: str = "Loop",
    max_inner_iterations: int = 60,
    max_outer_iterations: int = 12,
    observer: Observer | None = None,
    write_allowed_list: list[str] | None = None,
    read_only_bash: bool = False,
    include_bash: bool = True,
    include_done: bool = True,
    accept_stop: Callable | None = None,
    on_iteration_end: Callable | None = None,
    summarize: SummarizeFn | None = None,
    build_prompt: BuildPromptFn | None = None,
) -> LoopAgent:

    fs = scoped_file_tools(project_dir, write_allowed_list=write_allowed_list)
    bash_tools = (
        scoped_bash(project_dir, write=not read_only_bash) if include_bash else []
    )
    tools: list[Callable] = [
        *fs,
        *bash_tools,
        *(extra_tools or []),
    ]
    if include_done:
        tools.append(done)

    worker = Agent(
        name=worker_name,
        instruction=instruction,
        llm=build_llm(model_alias),
        tools=tools,
        memory_path=memory_path,
        max_iterations=max_inner_iterations,
        observer=observer,
    )
    return LoopAgent(
        name=loop_name,
        worker=worker,
        max_iterations=max_outer_iterations,
        summarize=summarize,
        build_prompt=build_prompt,
        accept_stop=accept_stop,
        on_iteration_end=on_iteration_end,
        observer=observer,
    )

__all__ = ["done", "build_loop_agent"]
