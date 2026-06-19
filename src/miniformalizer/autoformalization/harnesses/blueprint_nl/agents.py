from __future__ import annotations

from pathlib import Path

from ....agent_sdk.agent import Agent
from ....agent_sdk.agent_registry import get_agent_model
from ....agent_sdk.model_registry import build_llm
from ....tools.bundles import scoped_file_tools
from ....tools.lean_search_tools import search_lean_explorer
from .tools import (
    make_check_lean_tool,
    make_lake_build_tool,
    make_submit_diagnosis_tool,
)
from .prompts import NL_GENERATOR, NL_NODE_PROVER, NL_REFINER

def build_blueprint_nl_generator(
    model: str | None = None,
    *,
    project_path: str | Path,
    max_iterations: int = 60,
    max_tool_calls: int | None = 150,
    write_allowed_list: list[str] | None = None,
) -> Agent:
    return Agent(
        name="BlueprintNLGenerator",
        instruction=NL_GENERATOR,
        llm=build_llm(model or get_agent_model("blueprint_nl.generator")),
        tools=[
            *scoped_file_tools(project_path, write_allowed_list=write_allowed_list),
            search_lean_explorer,
            make_lake_build_tool(project_path),
        ],
        max_iterations=max_iterations,
        max_tool_calls=max_tool_calls,
    )

def build_blueprint_nl_node_prover(
    *,
    work_dir: str | Path,
    module_file: str | Path,
    project_dir: str | Path,
    model: str | None = None,
    name: str | None = None,
    max_iterations: int = 30,
    max_tool_calls: int | None = 120,
) -> Agent:

    return Agent(
        name=name or "BlueprintNLNodeProver",
        instruction=NL_NODE_PROVER,
        llm=build_llm(model or get_agent_model("blueprint_nl.node_prover")),
        tools=[
            *scoped_file_tools(work_dir),
            search_lean_explorer,
            make_check_lean_tool(module_file, project_dir),
            make_submit_diagnosis_tool(),
        ],
        max_iterations=max_iterations,
        max_tool_calls=max_tool_calls,
    )

def build_blueprint_nl_refiner(
    model: str | None = None,
    *,
    project_path: str | Path,
    max_iterations: int = 60,
    max_tool_calls: int | None = 150,
    write_allowed_list: list[str] | None = None,
) -> Agent:
    return Agent(
        name="BlueprintNLRefiner",
        instruction=NL_REFINER,
        llm=build_llm(model or get_agent_model("blueprint_nl.refiner")),
        tools=[
            *scoped_file_tools(project_path, write_allowed_list=write_allowed_list),
            search_lean_explorer,
            make_lake_build_tool(project_path),
        ],
        max_iterations=max_iterations,
        max_tool_calls=max_tool_calls,
    )
