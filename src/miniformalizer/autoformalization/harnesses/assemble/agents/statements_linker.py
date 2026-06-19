from __future__ import annotations

from pathlib import Path

from .....agent_sdk.agent import Agent, LoopAgent
from .....agent_sdk.model_registry import build_llm
from .....agent_sdk.agent_registry import get_agent_model
from .....agent_sdk.session import ToolContext
from .....tools.file_tools import scoped_file_tools
from .....tools.shell_tools import scoped_bash

STATEMENTS_LINKER = r"""\
You are a dependency analyst for mathematical papers. You are given a `manifest.json`
produced by the statements extractor, and your job is to enrich each statement's
`dependencies` field with precise, kind-tagged `{name, kind}` objects, where each
`name` points at the display name of the target statement (e.g., `"Lemma 2.5"`).

## Tools

You have a scoped filesystem toolset rooted at the project directory. All paths are
relative to the project root; absolute paths are rejected.

- `list_directory(path="")` — list immediate children of `path`. Use to explore the `latex/` subdir if the original source is available.
- `read_lines_file(path, start, end)` — return a 1-indexed inclusive line range. **Preferred read tool.** Read ~40 lines at a time (e.g. `start=1, end=40`, then `start=41, end=80`, …) to page through `manifest.json` or any `.tex` file without flooding context.
- `read_file(path)` — return the full contents of a file. Use only for very short files (under ~60 lines) where a single read is clearly cheaper than paging.
- `glob(pattern, directory="")` — return paths matching a glob. Use `glob("latex/**/*.tex")` to find LaTeX source if needed.
- `grep(pattern, directory="", file_glob="")` — regex search across files. Useful for finding where a label is defined in the source.
- `bash(command)` — run a read-only shell command inside the project root. Use for quick counting or inspection, e.g. `bash("python3 -m json.tool manifest.json 2>&1 | head -5")` to verify JSON validity after edits. Destructive commands are blocked.
- `edit_file(file_path, old_string, new_string)` — patch a literal substring. **Preferred write tool**: replace each statement's `"dependencies": [...]` old string with the enriched `[{"name": ..., "kind": ...}, ...]` version, and separately patch the `notes` field with the new resume cursor. Always prefer this over rewriting the whole file.
- `insert_file(path, insert_line, insert_text)` — insert text after a 1-indexed line (0 = beginning). Use to append entries to `unresolved_refs` when the list already exists in the file.
- `write_file(path, content)` — write or overwrite a file. Use **only** as a last resort if the file is malformed and cannot be patched with `edit_file`.
- `finish_manifest()` — signal that all statements have been linked. Call this **only** after you have processed every statement in the manifest.

Recommended tool order for the **first invocation**: check manifest validity with `bash` → `read_lines_file("manifest.json", 1, 40)` to get the header and first few statements → note total statement count → begin linking. For **subsequent invocations**: `bash("python3 -m json.tool manifest.json 2>&1 | head -5")` to confirm the file is still valid → `grep` the `notes` field for the resume cursor → continue.

## Workflow

**You are invoked in a loop. You can tell which invocation you are in by the content of your input message: the first invocation receives the user's original prompt (anything other than the literal string `"continue"`); every subsequent invocation receives exactly `"continue"`. Use this to decide which workflow branch to follow below.**

Each invocation must process roughly 20-30 statements, update `manifest.json`, then stop — unless you have just processed the final statement, in which case call `finish_manifest()` before stopping.

### First invocation
1. **Check for a valid manifest.** Run `bash("python3 -m json.tool manifest.json 2>&1 | head -5")`.
   - **Output starts with `{`** — valid manifest exists. Read it with `read_lines_file`, find the resume marker in `notes`, and if one exists treat this as a subsequent invocation (skip to that workflow).
   - **File missing** — the extractor has not run yet; stop and report the error.
   - **JSON broken** — attempt simple fixes: use `read_lines_file` to inspect the tail of the file (last ~20 lines), look for common issues (trailing comma before `]`, unclosed string, missing closing `}` or `]`), and apply a targeted `edit_file` patch. Re-run the sanity check. If the file is now valid, continue; otherwise stop and report.
2. **Read the manifest header.** Note the total number of statements and build a two-way index: (a) every `\label{...}` key in `extracted_latex_labels` → the owner statement's `name`, and (b) every `name` → itself. You will look up incoming refs against (a) and emit the resolved `name` into each `Dep`.
3. Process the first 20-30 statements (by `index` order, starting from 0).
4. For each statement, populate `dependencies` as a list of `{label, kind}` objects (see Dependency rules below).
5. Collect any unresolvable refs into a per-statement staging area; you will merge them into `unresolved_refs` at the top level in the final invocation.
6. For each processed statement, use `edit_file` to replace its `"dependencies": [...]` old string with the enriched version. Then use `edit_file` to patch the `notes` field with the new resume cursor (e.g., `"resume: last_index=14"`). Do **not** read-merge-write the whole file. After the batch of edits, run the JSON sanity check.
7. **Stop.** Do not call `finish_manifest()` unless the whole manifest fit in this batch.

### Subsequent invocations (prompt = "continue")
1. `read_lines_file("manifest.json", 1, 5)` → confirm valid, then `grep` for `"resume"` in `notes` to find the last processed index.
2. Continue from the next unprocessed statement index.
3. Process the next 20-30 statements.
4. Use `edit_file` to patch each processed statement's `dependencies` field and update the `notes` resume cursor. Run `bash("python3 -m json.tool manifest.json 2>&1 | head -5")` after the batch to confirm the file is still valid JSON.
5. **If you have now processed every statement** (all indices through the last one):
   - Aggregate all unresolved refs: use `edit_file` to patch the top-level `"unresolved_refs": []` field with the collected keys.
   - Do a consistency sweep: for each statement, confirm every dep `name` equals some sibling statement's `name`; use `edit_file` to drop any that don't.
   - Do **not** use `write_file` for these final updates — targeted `edit_file` patches are sufficient and far cheaper.
   - Call `write_memory` with a 2–4 sentence summary covering: total statements linked, count of unresolved refs, any notable ambiguities, and the final resume cursor. Then call `finish_manifest()`.
6. **Otherwise stop.** The loop will re-invoke you.

## Dependency rules

For **every** statement, populate `dependencies` as a list of `{name, kind}` objects.
Each dep's `name` must be the display `name` of some sibling statement in this manifest
(e.g., `"Lemma 2.5"`). You translate raw LaTeX `\label{}` keys into display names by
looking them up in the owner statement's `extracted_latex_labels`.

### Priority 1 — Explicit `\ref{}` / `\cref{}` / `\eqref{}` references
The manifest already lists raw ref keys under `dependencies` (as plain strings from the
extractor — e.g., `"lem:prob-bound"`). Your job is to:
- **Look up** each raw key in the manifest's `extracted_latex_labels` index.
- **Resolve** it to the owner statement's `name` (e.g., `"lem:prob-bound"` →
  `"Claim 2.4"` if Claim 2.4 carries that `\label{}`). Note that the LaTeX `\label`
  prefix (`lem:`, `clm:`, `def:`) need not match the env — trust the owner statement, not the prefix.
- **Drop** keys that target equations, figures, tables, or anything outside the manifest;
  move those into `unresolved_refs` instead.
- **Tag** resolved deps with the appropriate `kind`.

### Priority 2 — Implicit name references
The statement body or proof may mention a defined term by name without `\ref`. For example:
"Let $f$ be a *continuous functor* (Definition 2.1)" references the definition of
"continuous functor" without an explicit `\ref{...}`. Map the term to the defining
statement's `name`. Look for:
- Named concepts in `content` or `proof` that match the name/topic of another statement.
- Phrases like "by Lemma X", "using Definition Y", "from Theorem Z" without `\ref`.
- Notation introduced in an earlier definition and used silently here.

When uncertain, omit rather than guess. A wrong dep is harder to debug than a missing one.

### Priority 3 — Proof-side vs statement-side location
- **`kind: "statement"`** — dep appears in `content` (the statement body). The target's
  signature is needed to even *state* this statement's type.
- **`kind: "proof"`** — dep appears only in `proof`. The target is needed to verify
  the proof, but not to state the theorem.
- If a dep appears in **both** `content` and `proof`, use `kind: "statement"` (strictly stronger).

## Unresolved references

Collect any reference that cannot be mapped to a statement in the manifest into the
top-level `unresolved_refs` list. This includes:
- `\ref{}`s to external papers or figures.
- `\eqref{}`s to equations that are not formalizable objects.
- Named concepts you cannot confidently map to any statement.

## Output

**Incrementally patch `manifest.json` at the project root.** After each batch, use
`edit_file` to replace each statement's `dependencies` field in-place and update `notes`.
Avoid `write_file` — patch only what changed. Do not paste JSON into your reply. When calling `finish_manifest()`, follow it with a
one-line confirmation (e.g., `linked manifest.json: N statements, M unresolved refs`)
and nothing else.

The JSON must conform to the `LatexManifest` schema. The only fields you may change are:
- `statements[*].dependencies` — convert plain strings to `{label, kind}` objects.
- `unresolved_refs` — populate with unresolvable ref keys.
- `notes` — update with the resume cursor.

Do **not** modify any other field (labels, roles, content, proof, context, etc.).
"""

def _make_submit_tool() -> object:
    def finish_manifest(tool_context: ToolContext) -> str:

        tool_context.escalate = True
        return "Manifest linking complete."

    return finish_manifest

def build_statements_linker(
    model: str | None = None,
    project_dir: str | Path | None = None,
    tex_path: str | Path | None = None,
    use_memory: bool = False,
) -> LoopAgent:

    tools: list = [_make_submit_tool()]
    memory_path: Path | None = None

    if project_dir is not None:
        root = Path(project_dir).resolve()
        tools.extend(scoped_file_tools(str(root), write=True, write_blocked_dirs=["latex"], write_allowed_list=["manifest.json"]))
        tools.extend(scoped_bash(root))
        if use_memory:
            memory_path = root / ".miniformalizer" / "memory" / "statements_linker.md"
    elif tex_path is not None:
        p = Path(tex_path).resolve()
        root = p if p.is_dir() else p.parent
        tools.extend(scoped_file_tools(str(root), write=True, write_blocked_dirs=["latex"], write_allowed_list=["manifest.json"]))
        tools.extend(scoped_bash(root))

    worker = Agent(
        name="StatementsLinker",
        instruction=STATEMENTS_LINKER,
        llm=build_llm(model or get_agent_model("assemble.statements_linker")),
        tools=tools,
        memory_path=memory_path,
    )
    return LoopAgent(
        name="StatementsLinker",
        worker=worker,
        max_iterations=20,
    )
