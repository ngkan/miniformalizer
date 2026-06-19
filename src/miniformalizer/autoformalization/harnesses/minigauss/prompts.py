from __future__ import annotations

def base_instruction(
    *,
    max_iterations: int | None = None,
    max_tool_calls: int | None = None,
) -> str:

    lines: list[str] = []
    if max_iterations is not None:
        lines.append(f"- **Max iterations**: {max_iterations}. Each round-trip to the LLM counts as one iteration.")
    if max_tool_calls is not None:
        lines.append(f"- **Max tool calls**: {max_tool_calls} total across all iterations.")
    if not lines:
        return ""
    constraints = "\n".join(lines)
    return (
        "## Operating constraints\n\n"
        "You are running under hard resource limits enforced by the harness:\n\n"
        f"{constraints}\n\n"
        "When you are approaching these limits, prefer a partial answer or a "
        "clear stopping summary over silence. Do not waste calls on actions "
        "that cannot progress the task within the remaining budget."
    )

def prove(target: str) -> str:
    return (
        f"Use the lean4 skill `prove` to close the goal in: {target}.\n"
        "Use the lean-lsp MCP tools (lean_goal, lean_multi_attempt, "
        "lean_local_search, lean_leansearch) for fast feedback. "
        "Stop when the goal is verified, or when you get stuck after several attempts."
    )

def autoprove(target: str, max_cycles: int = 6) -> str:
    return (
        f"Use the lean4 skill `autoprove` on: {target}.\n"
        f"Run up to {max_cycles} plan→work→checkpoint→review cycles. "
        "Auto-commit each verified checkpoint. Stop when verified, stuck, or max cycles reached."
    )

def formalize(target: str) -> str:
    return (
        f"Use the lean4 skill `formalize` to translate this informal statement "
        f"into a Lean 4 theorem signature with `sorry`:\n\n{target}\n\n"
        "Match types and quantifiers carefully. Search Mathlib for existing "
        "definitions before introducing new ones. Do not attempt the proof."
    )

def loop_prove(target: str) -> str:
    return (
        f"Iteratively prove the Lean 4 theorem in: {target}\n\n"
        "Each iteration: read the file, improve the proof (replace sorry or fix errors), "
        "write the file, then use lean-lsp-mcp (lean_diagnostic_messages) to check it. "
        "When there are zero errors and no sorry, call proof_done to stop the loop. "
        "Prefer short proofs: omega, ring, simp [*], aesop, tauto, decide."
    )

def latex_statement(kind: str, body: str, out_path: str, name: str = "") -> str:
    label = f" ({name})" if name else ""
    return (
        f"Translate the following LaTeX {kind}{label} into a Lean 4 theorem signature "
        f"with `sorry` as the proof body.\n\n"
        f"LaTeX source:\n```latex\n{body}\n```\n\n"
        "Steps:\n"
        "1. Identify the mathematical objects, types, and relations.\n"
        "2. Search Mathlib (search_lean_explorer, lean_local_search) for matching definitions.\n"
        "3. Draft a well-typed `theorem` declaration; use `sorry` as the proof.\n"
        "4. Validate the signature compiles: run_lean_snippet with `import Mathlib` at the top.\n"
        "   Fix any type errors before writing.\n"
        f"5. Write the final Lean 4 declaration to: {out_path}\n\n"
        "Do NOT attempt the proof — only produce a compilable statement."
    )

def autoformalize(source: str, target: str, out: str) -> str:
    return (
        f"Use the lean4 skill `autoformalize` end-to-end.\n"
        f"Source document: {source}\n"
        f"Claim to formalize: {target}\n"
        f"Write the result to: {out}\n\n"
        "Steps: (1) formalize the statement, (2) attempt the proof via autoprove, "
        "(3) checkpoint on success. Use lean-lsp MCP for verification throughout."
    )
