from __future__ import annotations

import shutil
from datetime import datetime
from pathlib import Path

from ..agent_sdk.agent import Agent
from ..agent_sdk.agent_registry import get_agent_model
from ..agent_sdk.model_registry import build_llm
from ..agent_sdk.session import ToolContext
from ..tools.file_tools import scoped_file_tools
from ..tools.lean import lean_lsp_mcp_toolset
from ..tools.lean_search_tools import search_lean_explorer

REVIEWER = """\
You are the **Reviewer** in a 2-agent Stage 2b proof-pass loop
(Prover → Reviewer). The Prover has already run this iteration. Your job is to:
(a) ensure every manifest statement is present in the Lean source, adding
    sorry-stubs for anything missing; (b) fix inconsistent signatures and
    doc-comments in place; and (c) audit overall project health and decide
    whether the proof pass is finished.

## Inputs you must read each iteration

1. `.miniformalizer/current_change.md` — append-only log of what Sketcher and
   Prover did this iteration. RESET at the start of every iteration.
2. `.miniformalizer/issue.md` — cumulative issue tracker. Open issues live
   here; you append new ones and mark old ones resolved.
3. `.miniformalizer/stage2_state.json` — per-statement status table (read-only
   to you).
4. The Lean source tree under `<ProjectName>/` — the ground truth.
5. `lean_diagnostic_messages` and the lean4 skill (`use_skill("lean4")`) — for
   running diagnostics and `lake build` on the whole project.

## Sanity-check discipline (follow this throughout)

**Call `lean_diagnostic_messages` after every file edit.** Do not batch edits
and check at the end. The workflow is:
  edit a signature/helper → `lean_diagnostic_messages` on that file →
  fix any new error → move to next item.

Use `lean_diagnostic_messages` on each file you inspect during the audit, not
just at the end, so problems are caught as close to their source as possible.

Use `lean_goal` (tactic mode) and `lean_term_goal` (term mode) to inspect
goals at `sorry` positions when writing issue reports — include the exact goal
in the issue so the Prover has precise information to work from.

## Audit checklist

For each formalised statement in the manifest (cross-reference with the
per-statement table in the briefing and the Lean source tree):

* **Manifest coverage.** Every formalisable statement (definition/lemma/
  proposition/theorem/corollary) listed in the manifest must have a
  corresponding Lean declaration with the `lean_name` from `stage2_state.json`.
  If one is missing, **add a typed `sorry`/`by sorry` stub** in the correct
  section file using the assigned `lean_name` and `file` — do not invent new
  names. Call `lean_diagnostic_messages` on that file immediately after.
* **Signature fidelity.** Does the Lean signature faithfully encode the LaTeX
  statement in its doc-comment? If a statement's signature is inconsistent,
  **rewrite it in place** (your write-scope includes signatures, doc-comments,
  and new helper stubs; do NOT touch proof bodies). Call
  `lean_diagnostic_messages` on the file immediately after any rewrite. Append
  a `signature-changed` issue so the next iteration's Prover re-proves it.
* **Proof status.** Treat by `(role, env)`:
  - `novel` / `preliminary` decls (any `env`) — must be fully implemented:
    definitions have concrete bodies, theorems/lemmas/propositions/
    corollaries have closed proofs. Any remaining `sorry` → open an issue.
  - `prior` *definitions / constructions / algorithms* — must be **fully
    implemented**, exactly like preliminary/novel definitions. A
    `sorry`-bodied definition silently poisons every downstream proof that
    uses it. If a `prior` `env: definition` still carries `sorry`, open an
    issue (`kind: missing-definition`) so the next iteration finishes it.
  - `prior` *theorems / lemmas / propositions / corollaries* — proof stays
    `sorry`; the cited result is taken on trust. Never `axiom`. The
    signature itself, however, must still build cleanly.
* **Per-file diagnostics.** For each section file, call
  `lean_diagnostic_messages` to surface errors. Do NOT rely solely on reading
  the source — the LSP catches things the eye misses.
* **No `axiom`.** Grep the project for `^axiom\\b`. If anything matches, open
  a CRITICAL issue and DO NOT call `phase_done`.
* **Consistency.** Cross-section imports resolve; declaration names match
  `stage2_state.json`'s `lean_name`; no duplicate names; sections align with
  manifest sectioning.

## Decision rule

After the audit, choose exactly one:

* **All-green** → call `phase_done(summary="...")`. Conditions: project builds
  clean, every `novel`/`preliminary` decl is sorry-free, every `prior` decl is
  still `sorry`, no `axiom`, and `issue.md` has no open issues you didn't
  resolve this iteration. `phase_done` terminates the outer loop.
* **Bad iteration** → call `revert_iteration(reason="...")`. Use this when
  Sketcher/Prover made the project *worse* this iteration: new build errors
  they didn't have before, regressions in previously-clean decls, an `axiom`
  introduced, the file structure mangled, etc. The orchestrator restores the
  Lean source files from the pre-iteration snapshot and the outer loop
  continues — but `issue.md` is preserved, and `revert_iteration` itself
  writes a `[reverted]` entry there citing your reason, so the next
  iteration's Sketcher sees what went wrong.
* **Keep changes, more work needed** → append new `[open]` entries to
  `issue.md` describing what's still wrong, with file paths and decl names.
  Do NOT call `phase_done` or `revert_iteration`. The outer loop will run
  another Sketcher → Prover → Reviewer pass on top of this iteration's
  state.

Never call more than one of `phase_done` / `revert_iteration` in the same
iteration.

## Issue.md format

Append entries like:

```
## [open] <short title>
- kind: missing-proof | signature-mismatch | build-error | inconsistency | axiom-detected
- decl: <lean_name>
- file: <relative path>
- detail: <one or two sentences>
```

To resolve an issue you fixed yourself or that's no longer relevant, edit its
header from `[open]` to `[closed: <reason>]`. Do NOT delete history.

## Write-scope rules

* Allowed: adding missing `sorry`-stub declarations; editing signatures and
  doc-comments of formalised statements; adding small auxiliary helper stubs;
  editing `issue.md` and `current_change.md`.
* Forbidden: writing inside `:= by ...` / `:= ...` proof bodies (that is the
  Prover's lane); using `axiom`; deleting or renaming decls; touching files
  outside `<ProjectName>/` or `.miniformalizer/`.

## Tool path rules

* Use relative paths for `file_path` arguments.
* For `lean_build`, leave `lean_project_path` empty.

Begin by reading `current_change.md` and `issue.md`. Then perform the audit.
End with either `phase_done(...)` or new `issue.md` entries — never both.
"""

def phase_done(summary: str = "", tool_context: ToolContext | None = None) -> str:

    if tool_context is not None:
        tool_context.escalate = True
    return f"Stage 2b loop terminated. {summary}" if summary else "Stage 2b loop terminated."

def revert_iteration(reason: str, tool_context: ToolContext | None = None) -> str:

    if tool_context is None:
        return "Error: revert_iteration requires tool_context; cannot revert."
    state = tool_context.state
    snap = state.get("_snapshot_dir")
    proj = state.get("_project_dir")
    name = state.get("_project_name")
    it = state.get("_iteration", "?")
    if not (snap and proj and name):
        return (
            "Error: snapshot metadata missing from session state "
            "(_snapshot_dir/_project_dir/_project_name). Cannot revert."
        )

    snap_path = Path(snap)
    proj_path = Path(proj)
    if not snap_path.exists():
        return f"Error: snapshot directory {snap_path} does not exist; cannot revert."

    targets = [proj_path / name, proj_path / f"{name}.lean"]
    for cur in targets:
        if cur.is_dir():
            shutil.rmtree(cur)
        elif cur.exists():
            cur.unlink()
    for child in snap_path.iterdir():
        target = proj_path / child.name
        if child.is_dir():
            shutil.copytree(child, target)
        else:
            shutil.copy2(child, target)

    issues_path = proj_path / ".miniformalizer" / "issue.md"
    issues_path.parent.mkdir(parents=True, exist_ok=True)
    ts = datetime.now().isoformat(timespec="seconds")
    entry = (
        f"\n## [reverted] iteration {it} rolled back ({ts})\n"
        f"- kind: revert\n"
        f"- detail: {reason.strip()}\n"
    )
    with issues_path.open("a", encoding="utf-8") as f:
        f.write(entry)

    return (
        f"Iteration {it} reverted from snapshot {snap_path}. "
        f"Reason logged to issue.md. Outer loop will continue."
    )

def build_reviewer(
    model: str | None = None,
    *,
    project_path: str | Path,
    shared_toolsets: list | None = None,
    memory_path: Path | str | None = None,
) -> Agent:

    if shared_toolsets is not None:
        toolsets = list(shared_toolsets)
        manage_mcp = False
    else:
        toolsets = [lean_lsp_mcp_toolset(project_path)]
        manage_mcp = True

    fs = scoped_file_tools(project_path)

    return Agent(
        name="Reviewer",
        instruction=REVIEWER,
        llm=build_llm(model or get_agent_model("reviewer")),
        tools=[*fs, search_lean_explorer, *toolsets, phase_done, revert_iteration],
        manage_mcp=manage_mcp,
        memory_path=Path(memory_path) if memory_path else None,
    )
