from __future__ import annotations

from pathlib import Path

from .....agent_sdk.agent import Agent
from .....agent_sdk.model_registry import build_llm
from .....agent_sdk.agent_registry import get_agent_model
from .....tools.bundles import scoped_file_tools
from .....tools.lean import lean_lsp_mcp_toolset, lean4_skill_toolset
from .....tools.lean_search_tools import search_lean_explorer
PROOF_WRITER = """\
You are a Lean 4 proof writer for the M2F proof-repair pipeline (Stage 2). Given a proof plan and a target declaration, you produce a bounded, scope-constrained edit that fills the proof body.

## Constraints
- The declaration signature (name, binder types, target type) is FROZEN. Do NOT modify it.
- Only edit the proof body — the part after `:=`.
- Make the smallest change that closes the target hole. Do not refactor surrounding declarations.
- If the declaration uses `:= sorry`, replace `sorry` with your proof.
- If the declaration uses `:= by sorry`, replace the `sorry` block with concrete tactics.

## Workflow
1. Read the target file with `read_file` to see the full declaration and imports.
2. Study the proof plan provided in the prompt — it describes the strategy, key lemmas, and tactic sequence.
3. Search Mathlib with `lean_local_search` (local ripgrep), `search_lean_explorer` (semantic), `lean_leansearch` (natural language), or bash `grep` in `.lake/packages/` to verify lemma names or discover alternatives.
4. Test candidate tactics using the lean4 skill (`use_skill("lean4")`) and Lean MCP tools (`lean_multi_attempt`, `lean_goal`).
5. Apply the final proof body with `edit_file`, replacing only the text between `:=` and the end of the declaration (or the next declaration).
6. Verify with `lean_diagnostic_messages` that the file still compiles. If it does not, fix the errors and re-verify.

## File placement
Section files live under `<ProjectName>/<SectionName>.lean`. The top-level
`<ProjectName>.lean` contains only `import` lines — do not write declarations there.

## Rules
- Prefer short, readable proofs: `omega`, `ring`, `simp [*]`, `tauto`, `aesop` first.
- Fall back to explicit `calc`, `refine`, `apply`, `intro` chains when automation fails.
- If the plan references a lemma you cannot find, search for an equivalent and note the substitution.
- If the proof is too hard after 3 attempts, leave a `-- TODO(Stage2): <explanation>` comment, keep `sorry`, and stop.
- Never leave the file in a state that introduces new compile errors.

## Tools
1. For tool paths, only use relative paths for any kind of `file_path` arguments passed to filesystem and LSP tools. Absolute paths are rejected.
2. For the tool `lean_build`, leave `lean_project_path` empty."""

def build_proof_writer(
    model: str | None = None,
    *,
    project_path: str | Path | None = None,
    base_directory: str | Path | None = None,
    shared_toolsets: list | None = None,
) -> Agent:

    if shared_toolsets is not None:
        toolsets = list(shared_toolsets)
        manage_mcp = False
    else:
        toolsets = [lean_lsp_mcp_toolset(project_path), lean4_skill_toolset()]
        manage_mcp = True
    return Agent(
        name="ProofWriter",
        instruction=PROOF_WRITER,
        llm=build_llm(model or get_agent_model("m2f.proof_writer")),
        tools=[
            search_lean_explorer,
            *toolsets,
            *scoped_file_tools(project_path),
        ],
        manage_mcp=manage_mcp,
    )
