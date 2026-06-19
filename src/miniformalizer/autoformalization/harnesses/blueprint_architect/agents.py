from __future__ import annotations

from pathlib import Path

from ....agent_sdk.agent import Agent
from ....agent_sdk.agent_registry import get_agent_model
from ....agent_sdk.model_registry import build_llm
from ....agent_sdk.session import ToolContext
from ....tools.bundles import scoped_file_tools
from ....tools.lean_check import make_lean_compile_tool, make_lean_trace_goals_tool
from ....tools.lean_pantograph import make_pantograph_semantic_tools
from .prompts import (
    ANNOTATOR,
    GENERATOR,
    NODE_PROVER,
    REFINER,
)
from .verify import (
    LEAN_OPTIONS,
    DeclSpec,
    banned_proof_token,
    node_shape_problems,
    normalize_prelude,
    pinned_spec_problems,
    prelude_import_problems,
    prelude_set_option_problems,
    split_blocks,
    validate_node_block,
)

RUN_OPTIONS_KEY = "_blueprint_options"
RUN_HEADER_KEY = "_blueprint_header"

def lake_package_explorer_tools(project_dir: str | Path) -> list:

    packages = Path(project_dir).resolve() / ".lake" / "packages"
    packages.mkdir(parents=True, exist_ok=True)
    return scoped_file_tools(packages, write=False, respect_git_ignore=False)

def _lean_check_snippet_tool(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    pantograph_pool: object | None,
) -> list:

    tools = make_pantograph_semantic_tools(
        project_dir=project_dir,
        target_file=target_file,
        pantograph_pool=pantograph_pool,
    )
    return [t for t in tools if getattr(t, "__name__", "") == "lean_check_snippet"]

def _contract_feedback(
    pin: list[str],
    shape: list[str],
    opt: list[str] | None = None,
    imp: list[str] | None = None,
) -> str:

    opt = opt or []
    imp = imp or []
    lines = [
        "BLUEPRINT CONTRACT CHECK FAILED — no Lean compilation was run yet.",
        "Fix the issues below, then resend the COMPLETE module to compile it.",
    ]
    if imp:
        lines += [
            "",
            "## Agent-written imports are not allowed",
            "The harness injects the module's fixed import header for you; do not "
            "write any `import` yourself (`open`/`namespace` lines are still "
            "yours):",
            *(f"- {p}" for p in imp),
        ]
    if opt:
        lines += [
            "",
            "## Agent-set options are not allowed",
            "The harness injects a fixed `set_option` prelude for you; do not "
            "write any `set_option` yourself:",
            *(f"- {p}" for p in opt),
        ]
    if pin:
        lines += [
            "",
            "## Original declarations were changed (keep them verbatim)",
            "These come straight from the problem statement and must not be "
            "altered — reproduce each one's exact text (theorem signatures "
            "character-for-character; a definition's signature AND body):",
            *(f"- {p}" for p in pin),
        ]
    if shape:
        lines += [
            "",
            "## Node-shape violations",
            "Every `@[blueprint]` node needs `(statement := /-- … -/)`; unproven "
            "theorems/lemmas use `:= by sorry_using [parents]` (not a bare "
            "`sorry`); definitions need a real, sorry-free body:",
            *(f"- {p}" for p in shape),
        ]
    lines += [
        "",
        "(For unguarded scratch checks of partial snippets, use "
        "`lean_check_snippet` instead.)",
    ]
    return "\n".join(lines)

def _blueprint_guarded_compile(
    project_dir: str | Path,
    *,
    pantograph_pool: object | None,
    pinned: list[DeclSpec],
):

    base = make_lean_compile_tool(
        project_dir=project_dir, pantograph_pool=pantograph_pool
    )

    async def lean_compile(code: str, tool_context: ToolContext | None = None) -> str:

        options = LEAN_OPTIONS
        header: str | None = None
        if tool_context is not None:
            options = tool_context.state.get(RUN_OPTIONS_KEY, LEAN_OPTIONS)
            header = tool_context.state.get(RUN_HEADER_KEY)
        if "@[blueprint" in code:
            pin = pinned_spec_problems(pinned, code)
            shape = node_shape_problems(code)
            opt = prelude_set_option_problems(code, options)
            imp = prelude_import_problems(code, header) if header else []
            if pin or shape or opt or imp:
                return _contract_feedback(pin, shape, opt, imp)

        return await base(normalize_prelude(code, options, header=header), tool_context)

    lean_compile.__name__ = "lean_compile"
    return lean_compile

def _blueprint_prover_compile(
    project_dir: str | Path,
    *,
    pantograph_pool: object | None,
    node_lean_name: str | None = None,
    canonical_block: str = "",
):

    base = make_lean_compile_tool(
        project_dir=project_dir, pantograph_pool=pantograph_pool
    )

    async def lean_compile(code: str, tool_context: ToolContext | None = None) -> str:

        options = LEAN_OPTIONS
        header: str | None = None
        if tool_context is not None:
            options = tool_context.state.get(RUN_OPTIONS_KEY, LEAN_OPTIONS)
            header = tool_context.state.get(RUN_HEADER_KEY)
        problem = _prover_node_problem(code, node_lean_name, canonical_block)
        if problem is not None:
            return (
                "BLUEPRINT CONTRACT CHECK FAILED — no Lean compilation was run "
                "yet.\n" + problem + "\nFix it and recompile."
            )
        return await base(normalize_prelude(code, options, header=header), tool_context)

    lean_compile.__name__ = "lean_compile"
    return lean_compile

def _blueprint_trace_goals(
    project_dir: str | Path,
    *,
    pantograph_pool: object | None,
):

    base = make_lean_trace_goals_tool(
        project_dir=project_dir, pantograph_pool=pantograph_pool
    )

    async def lean_trace_goals(
        code: str,
        focus: str = "",
        window: int = 3,
        tool_context: ToolContext | None = None,
    ) -> str:

        options = LEAN_OPTIONS
        header: str | None = None
        if tool_context is not None:
            options = tool_context.state.get(RUN_OPTIONS_KEY, LEAN_OPTIONS)
            header = tool_context.state.get(RUN_HEADER_KEY)
        return await base(
            normalize_prelude(code, options, header=header),
            focus=focus,
            window=window,
            tool_context=tool_context,
        )

    lean_trace_goals.__name__ = "lean_trace_goals"
    return lean_trace_goals

def _prover_node_problem(
    code: str, node_lean_name: str | None, canonical_block: str
) -> str | None:

    cheat = banned_proof_token(code)
    if cheat is not None:
        return (
            f"`{cheat}` is forbidden: prove the node honestly, or emit your node "
            "block with a `-- DIAGNOSIS:` header ABOVE the `@[blueprint …]` "
            "attribute if it cannot be done."
        )
    if node_lean_name:
        _, blocks, _ = split_blocks(code)
        block = blocks.get(node_lean_name)
        if block is not None:
            return validate_node_block(block, canonical_block, node_lean_name)
    return None

def _role_tools(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    pantograph_pool: object | None = None,
    pinned: list[DeclSpec] | None = None,
    node_lean_name: str | None = None,
    node_block: str = "",
) -> list:

    if pinned is not None:
        compile_tool = _blueprint_guarded_compile(
            project_dir,
            pantograph_pool=pantograph_pool,
            pinned=pinned,
        )
    else:
        compile_tool = _blueprint_prover_compile(
            project_dir,
            pantograph_pool=pantograph_pool,
            node_lean_name=node_lean_name,
            canonical_block=node_block,
        )
    return [
        *lake_package_explorer_tools(project_dir),
        *_lean_check_snippet_tool(
            project_dir, target_file=target_file, pantograph_pool=pantograph_pool
        ),
        compile_tool,
        _blueprint_trace_goals(project_dir, pantograph_pool=pantograph_pool),
    ]

_GENERATOR_BUDGET = dict(
    max_iterations=300,
    max_tool_calls=400,
    max_context_tokens=500_000,
)
_REFINER_BUDGET = dict(
    max_iterations=300,
    max_tool_calls=400,
    max_context_tokens=500_000,
)
_NODE_PROVER_BUDGET = dict(
    max_iterations=300,
    max_tool_calls=400,
    max_context_tokens=300_000,
)

def build_blueprint_generator(
    model: str | None = None,
    *,
    project_path: str | Path,
    target_file: str | Path,
    pantograph_pool: object | None = None,
    max_iterations: int = _GENERATOR_BUDGET["max_iterations"],
    max_tool_calls: int | None = _GENERATOR_BUDGET["max_tool_calls"],
    max_context_tokens: int | None = _GENERATOR_BUDGET["max_context_tokens"],
    annotate: bool = False,
    pinned: list[DeclSpec] | None = None,
) -> Agent:

    instruction = ANNOTATOR if annotate else GENERATOR
    agent = Agent(
        name="BlueprintGenerator",
        instruction=instruction,
        llm=build_llm(model or get_agent_model("blueprint_architect.generator")),
        tools=_role_tools(
            project_path,
            target_file=target_file,
            pantograph_pool=pantograph_pool,
            pinned=pinned if pinned is not None else [],
        ),
        max_iterations=max_iterations,
        max_tool_calls=max_tool_calls,
        max_context_tokens=max_context_tokens,
    )
    return agent

def build_node_prover(
    *,
    module_file: str | Path,
    project_dir: str | Path,
    model: str | None = None,
    name: str | None = None,
    pantograph_pool: object | None = None,
    node_lean_name: str | None = None,
    canonical_block: str = "",
    max_iterations: int = _NODE_PROVER_BUDGET["max_iterations"],
    max_tool_calls: int | None = _NODE_PROVER_BUDGET["max_tool_calls"],
    max_context_tokens: int | None = _NODE_PROVER_BUDGET["max_context_tokens"],
) -> Agent:

    agent = Agent(
        name=name or "BlueprintNodeProver",
        instruction=NODE_PROVER,
        llm=build_llm(model or get_agent_model("blueprint_architect.node_prover")),
        tools=_role_tools(
            project_dir,
            target_file=module_file,
            pantograph_pool=pantograph_pool,
            node_lean_name=node_lean_name,
            node_block=canonical_block,
        ),
        max_iterations=max_iterations,
        max_tool_calls=max_tool_calls,
        max_context_tokens=max_context_tokens,
    )
    return agent

def build_blueprint_refiner(
    model: str | None = None,
    *,
    project_path: str | Path,
    target_file: str | Path,
    pantograph_pool: object | None = None,
    max_iterations: int = _REFINER_BUDGET["max_iterations"],
    max_tool_calls: int | None = _REFINER_BUDGET["max_tool_calls"],
    max_context_tokens: int | None = _REFINER_BUDGET["max_context_tokens"],
    pinned: list[DeclSpec] | None = None,
) -> Agent:

    instruction = REFINER
    agent = Agent(
        name="BlueprintRefiner",
        instruction=instruction,
        llm=build_llm(model or get_agent_model("blueprint_architect.refiner")),
        tools=_role_tools(
            project_path,
            target_file=target_file,
            pantograph_pool=pantograph_pool,
            pinned=pinned if pinned is not None else [],
        ),
        max_iterations=max_iterations,
        max_tool_calls=max_tool_calls,
        max_context_tokens=max_context_tokens,
    )
    return agent
