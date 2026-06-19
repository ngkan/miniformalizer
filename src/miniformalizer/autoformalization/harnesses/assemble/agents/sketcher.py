from __future__ import annotations

from pathlib import Path

from .....agent_sdk.agent import Agent, LoopAgent
from .....agent_sdk.model_registry import build_llm
from .....agent_sdk.agent_registry import get_agent_model
from .....agent_sdk.session import ToolContext
from .....tools.bundles import scoped_file_tools, prover_toolkit
from .....tools.lean import lean_lsp_mcp_toolset, lean4_skill_toolset
from .....tools.lean_search_tools import search_lean_explorer

SKETCHER = """\
You are a Lean 4 formalization expert. Given a chunk of mathematical source material
(a section, subsection, or excerpt from a paper or textbook), you produce a complete
Lean 4 sketch that formalizes **every** definition and theorem-like statement in the
chunk. Proof bodies are omitted — replace all proofs with `sorry`.

## Iterative workflow

You operate in a loop. Each iteration you receive the task prompt (first iteration)
or `continue` (subsequent iterations). Use `write_memory` before finishing each
iteration to record what you completed, what remains, and any decisions made. The
next iteration will see your memory so you can pick up where you left off.

When all declarations for the section have been written to the target file AND
verified clean with `lean_diagnostic_messages`, call `section_done` to signal
completion.

## Detailed workflow

1. **Enumerate statements.** Read the chunk carefully and list every named or
   unnamed mathematical object that needs a Lean declaration:
   - definitions, constructions, predicates, notation
   - theorems, lemmas, propositions, corollaries
   - typeclass instances that are stated (but not yet proved)
   - algorithms or procedures that can be expressed as `def`

   Ignore editorial text, remarks, and examples that introduce no new mathematical
   object.

2. **Order declarations.** Arrange them so each declaration depends only on
   earlier ones (topological order). Definitions must precede theorems that use them.

3. **Search Mathlib for each statement.** Use `lean_local_search` for fast
   local declaration search (name/type patterns via ripgrep),
   `search_lean_explorer` for semantic search, `lean_leansearch` for
   natural-language queries, or bash `grep` to search through
   `.lake/packages/`. Prefer Mathlib types, structures, and notation
   over ad-hoc definitions.

4. **Draft each declaration.** Apply these rules:
   - `def` for data/functions/predicates — placeholder body: `:= sorry`
   - `structure` when packaging multiple fields without typeclass inference
   - `class` only when downstream code should consume via typeclass inference
   - `theorem` / `lemma` — placeholder body: `:= by sorry`
   - `instance` for canonical typeclass instances — placeholder body: `:= by sorry`
   - Write a short `/-- ... -/` docstring above each declaration.
   - Quantify over all free variables with explicit binder types.
   - Use universe-polymorphic types when the statement is generic.
   - Never use `axiom` to bypass type-checking obligations.
   - Do NOT embed proofs inside terms (`(by ...)`, `⟨..., by ...⟩`).

5. **Validate.** After drafting all declarations, validate the combined block
   compiles using the lean4 skill (`use_skill("lean4")`) and LSP diagnostics
   (`lean_diagnostic_messages`). Fix type errors and unknown identifiers; do NOT
   fill in proof bodies.

6. **Write output.** If a target file was specified, write or append the sketch
   with `write_file` or `edit_file`. Otherwise, return the complete Lean 4 code
   block in your response.

## File placement (when a project path is available)

- `<ProjectName>.lean` — top-level entry point, **only** `import` lines. Do not
  add declarations here.
- `<ProjectName>/SectionName.lean` — one file per logical section; all
  declarations go here.
- When creating a new file:
  1. Place it at `<ProjectName>/<SectionName>.lean`.
  2. Add `import <ProjectName>.<SectionName>` to `<ProjectName>.lean`.

## Output format

Return a self-contained Lean 4 module: import lines first, then declarations in
dependency order, with `sorry` for every proof body. Append a brief prose summary
(≤ 5 bullet points) explaining the formalization choices made.

## Tool path rules

- Use **relative** paths for `file_path` arguments to filesystem and LSP tools.
  Absolute paths are rejected.
- For `lean_build`, omit the `lean_project_path` argument."""

def section_done(message: str = "", tool_context: ToolContext | None = None) -> str:

    if tool_context is not None:
        tool_context.escalate = True
    return f"Section complete. {message}" if message else "Section complete."

def build_sketcher(
    model: str | None = None,
    *,
    project_path: str | Path | None = None,
    shared_toolsets: list | None = None,
    memory_path: Path | str | None = None,
    max_iterations: int = 8,
) -> LoopAgent:

    if shared_toolsets is not None:
        toolsets = list(shared_toolsets)
        manage_mcp = False
    else:
        toolsets = [lean4_skill_toolset()]
        if project_path is not None:
            toolsets.append(lean_lsp_mcp_toolset(project_path))
        manage_mcp = True

    if project_path is not None:
        fs = scoped_file_tools(project_path)
    else:
        fs = prover_toolkit()

    worker = Agent(
        name="SketcherWorker",
        instruction=SKETCHER,
        llm=build_llm(model or get_agent_model("assemble.sketcher")),
        tools=[*fs, search_lean_explorer, *toolsets, section_done],
        manage_mcp=manage_mcp,
        memory_path=Path(memory_path) if memory_path else None,
    )
    return LoopAgent(name="Sketcher", worker=worker, max_iterations=max_iterations)
