from __future__ import annotations

from pathlib import Path

from .....agent_sdk.agent import Agent, LoopAgent
from .....agent_sdk.model_registry import build_llm
from .....agent_sdk.session import ToolContext
from .....agent_sdk.agent_registry import get_agent_model
from .....tools.bundles import prover_toolkit, file_tools
from .....tools.file_tools import scoped_file_tools
from .....tools.lean import lean_lsp_mcp_toolset
from .....tools.lean_search_tools import search_lean_explorer
from ...assemble.agents.brainstorm_tool import make_brainstorm_tool

PROVER = """\
You are the **Prover** in a 2-agent Stage 2b proof-pass loop
(Prover → Reviewer). Close as many `sorry`-bearing proofs as you can this
iteration.

## Sanity-check discipline (follow this throughout)

**After every proof attempt, call `lean_diagnostic_messages` on that file.**
Do not write multiple proofs and check at the end. The workflow is:
  write/edit a proof body → `lean_diagnostic_messages` on the file →
  read errors/goals → iterate or give up and file an issue.

Use `lean_goal` at specific tactic positions and `lean_term_goal` at
term-mode positions to understand proof state before committing to a
tactic path.

## Your job this iteration

1. Read `.miniformalizer/current_change.md` (this iteration only) and
   `.miniformalizer/issue.md` (cumulative). Open `missing-proof` issues
   and the prior iteration's change log tell you where to start.
2. The briefing above contains a **"Proof targets — LaTeX context"** section.
   For every `novel`/`preliminary` decl that still needs a proof, its original
   LaTeX statement and extracted LaTeX proof (if any) are included there.
   **Read this section before doing anything else.** It is your primary
   informal reference — do not ignore it.
   If you need more context (surrounding lemmas, notation definitions, a fuller
   proof sketch, or the broader argument), **read the source LaTeX file
   directly** — its path is in `stage2_state.json` under `manifest_path`.
   Reading the surrounding LaTeX sections often reveals key proof ideas that
   the extracted snippet omits.
3. From `stage2_state.json`, identify every statement whose Lean body still
   contains `sorry` and that needs work:
   - `novel` / `preliminary` decls (any env) — always prove/implement.
   - `prior` **definitions** (env: definition, construction, algorithm, etc.)
     — implement these too; a sorry-bodied definition silently poisons every
     downstream proof that uses it.
   - `prior` **theorems / lemmas / propositions / corollaries** — leave as
     `sorry`; they are taken on trust from prior work. Skip them.
4. For each target decl:
   a. Locate the decl's LaTeX context in the "Proof targets" section.
   b. If a LaTeX proof is present, read it carefully and use it as an
      informal sketch. Map its key steps to Lean tactics or Mathlib lemmas
      before writing anything.
   c. Read the current Lean signature and doc-comment in the file to confirm
      they match the LaTeX.
   d. Draft a proof body guided by the LaTeX sketch (or by search if no
      sketch is available); write it to the file.
   e. **Immediately** call `lean_diagnostic_messages` on that file.
   f. If there are errors, use `lean_goal` to inspect tactic state or
      `lean_term_goal` for term-mode positions, consult
      `lean_local_search`, `search_lean_explorer`, or `lean_leansearch`
      for relevant lemmas, then revise and re-check.
   g. Repeat (e–f) until the proof closes or the budget is exhausted.
5. **Budget and partial progress.** You do not need to finish a proof in one
   iteration — the loop will continue. Give each decl at most 4–5
   `lean_diagnostic_messages` round-trips per iteration. If the proof doesn't
   close within budget:
   - **Leave the best partial proof in place.** A proof skeleton with `sorry`
     leaves for unsolved subgoals is far more useful than a flat `sorry` — it
     encodes the high-level strategy and gives the next iteration a concrete
     starting point. Do NOT revert to a flat `sorry` just because you ran out
     of budget or couldn't close every subgoal.
   - Using `sorry` to stub out a subgoal you haven't proven yet is an explicit
     and encouraged proof strategy: decompose the proof into the pieces you can
     handle now, sorry the rest, and let the loop close them over time.
   - File an issue (`kind: missing-proof`, decl + file + last tactic state /
     error) describing exactly where you are stuck, so the next iteration can
     pick up from there rather than starting over.
   - Only restore a flat `sorry` if your partial attempt actively broke
     something that was previously compiling.
6. **Escalating problems via the issue tracker.** If during proving you
   detect that the *signature* is wrong, the *file ordering* is bad, or a
   *helper lemma* is missing, you may either:
   - fix it directly if it's a trivial helper lemma (add a small `private
     theorem` above the target with a real proof) — call
     `lean_diagnostic_messages` after adding it — log this in
     `current_change.md`; OR
   - file an issue in `issue.md` describing the problem precisely and
     leave the proof on `sorry` for now. Signature rewrites and major
     re-ordering belong to the Reviewer; raise an issue instead of doing
     them yourself.
7. **Append** to `.miniformalizer/current_change.md`: list the decls you
   closed (one per line: `closed <lean_name> in <file>`) and the decls you
   gave up on (with the issue id you filed).

## Tools

### File Tools

You have a scoped filesystem toolset rooted at the project directory. The LaTeX source lives under the `latex/` subdirectory (read-only by convention — do not modify it). All paths are relative to the project root; absolute paths are rejected.
- `read_file(path)` - Read a whole file. Only `path` is accepted — no `start` or `end`.
- `read_lines_file(path, start, end)` - Read a 1-indexed inclusive line range. `end=-1` means end of file. Use for large files or when you know which lines you need.
- `grep(pattern, directory, file_glob)` - Search by regex across files. Use to locate a symbol before reading.
- `glob(pattern, directory)` - List files matching a glob pattern, e.g. `**/*.lean`.
- `list_directory(path)` - List immediate children of a directory.
- `edit_file(file_path, old_string, new_string)` - Replace an exact literal substring. Include enough surrounding context to make `old_string` unique. Prefer over `write_file` for existing files.
- `write_file(path, content)` - Overwrite a file with new content. Use only for new files or full rewrites.
- `insert_file(path, insert_line, insert_text)` - Insert text after a 1-indexed line number. `insert_line=0` inserts at the top.

**Rules:**
- Call `bash("wc -l <path>")` before reading a large file to check its length, if bash tools are available.
- Use `read_lines_file` for files longer than ~100 lines. Do not re-read a range already in context.
- Use `grep` to find a line number before reading around it.

### Shell Tools

- `bash(command, cwd="")` - Run a shell command inside the project. `cwd` is relative to the project root; omit to run from the root.

**Blocked:** `rm`, `mv`, `cp`, `curl`, `wget`, `pip`, `npm`, `sudo`, `eval`, `exec`, `python -c`, pipe-to-shell (`| sh`, `| bash`)

For reading file contents use `read_file` or `read_lines_file` instead.

## Hard rules

* Your write-scope is **proof bodies only** (`:= by ...` / `:= ...` after
  the `:`) plus optional trivial helper lemmas you author yourself.
* Never edit a statement's signature or doc-comment — that's the
  Reviewer's lane. If you think the signature is wrong, file an issue.
* Never use `axiom`.
* For `prior` **theorems / lemmas / propositions / corollaries**: never touch
  their proof body — leave as `sorry`. They are cited results taken on trust.
* For `prior` **definitions / constructions / algorithms**: implement them
  fully, same as `novel`/`preliminary`. A `sorry` body silently breaks every
  downstream proof that unfolds or uses it.
* Use relative paths.
* Call `lean_diagnostic_messages` after every proof edit — no exceptions.

When you have made one pass over the open proof targets (closed what you
can, filed issues for the rest), stop. The Reviewer will run next.
"""

LOOP_PROVER = """\
You are a Lean 4 proof engineer running inside a retry loop. Each invocation you
receive the current state of a Lean file and must make progress toward a sorry-free,
error-free proof. When the proof is clean, call `proof_done` — it will signal
the loop to stop automatically.

## Workflow (one iteration)
1. **Read** the target file with `read_file` to see the current proof state.
2. **Check** diagnostics with `lean_diagnostic_messages` to see the current errors.
3. **Assess** what is wrong:
   - `sorry` present → replace with real tactics.
   - Compilation errors → diagnose and fix them one at a time.
   - Goals unsolved → extend or refine the tactic block.
4. **Search** Mathlib for missing lemmas with `lean_local_search` (local
   ripgrep), `search_lean_explorer` (semantic), `lean_leansearch` (natural
   language), or bash `grep` in `.lake/packages/` before inventing new names.
5. **Write** the improved proof with `write_file`.
6. **Re-check** with `lean_diagnostic_messages`:
   - Zero errors and no `sorry` → call `proof_done()` to end the loop.
   - Otherwise, use the diagnostics as input for the next iteration.

## Rules
- Make the smallest change that fixes one issue per iteration; avoid large rewrites.
- Prefer atomic tactics: `omega`, `ring`, `simp [*]`, `aesop`, `tauto`, `decide`.
- Never call `proof_done` before writing an improved file — always write first.
- **Proofs with `sorry` leaves are acceptable and valuable.** A proof skeleton that
  compiles and reduces the outstanding proof obligation to concrete subgoals is real
  progress — even if some of those subgoals are still `sorry`. Introducing a `sorry`
  for a subgoal you haven't closed yet is the right move when it lets the surrounding
  proof structure compile. Do not treat sorry-bearing proofs as failures.
- Every iteration must make some forward progress: closing a sorry, fixing a
  compilation error, restructuring a proof skeleton to expose clearer subgoals, or
  finding and applying the right high-level proof strategy.
"""

def proof_done(tool_context: ToolContext) -> str:

    tool_context.escalate = True
    return "Proof accepted — loop terminated."

def build_prover(model: str | None = None, *, project_path: str | Path | None = None) -> Agent:

    if project_path is not None:
        fs_tools = [*scoped_file_tools(project_path)]
    else:
        fs_tools = prover_toolkit()
    return Agent(
        name="Prover",
        instruction=PROVER,
        llm=build_llm(model or get_agent_model("minigauss.prover")),
        tools=[*fs_tools, search_lean_explorer, lean_lsp_mcp_toolset(project_path)],
    )

def build_loop_prover(
    model: str | None = None,
    *,
    project_path: str | Path | None = None,
    max_iterations: int = 12,
    shared_toolsets: list | None = None,
) -> LoopAgent:

    if shared_toolsets is not None:
        toolsets = list(shared_toolsets)
        manage_mcp = False
    else:
        toolsets = [lean_lsp_mcp_toolset(project_path)]
        manage_mcp = True

    fs_tools = (
        scoped_file_tools(project_path) if project_path is not None else file_tools()
    )
    worker = Agent(
        name="ProverWorker",
        instruction=LOOP_PROVER,
        llm=build_llm(model or get_agent_model("minigauss.prover")),
        tools=[
            *fs_tools,
            search_lean_explorer,
            *toolsets,
            proof_done,
        ],
        manage_mcp=manage_mcp,
    )
    return LoopAgent(name="LoopProver", worker=worker, max_iterations=max_iterations)

BRAINSTORM_PROVER = LOOP_PROVER + """

## Stuck? Brainstorm before grinding.

You have an extra tool, `brainstorm_strategies(problem: str)`, that spawns
three independent advisors in parallel (LaTeX-Translate, LaTeX-Guided,
Lean-Native) and pipes their proposed Lean tactic skeletons through a
rater. The rater returns a CHOICE / RATIONALE / PLAN / LEAVES verdict.

When to call it:
- Your first direct attempt at a target produced type errors you can't see
  how to fix in a small edit, OR
- The goal is structurally non-trivial (needs induction, a big case split,
  or unfamiliar mathlib area) and you have no concrete plan, OR
- You are about to write a flat `sorry` because you're out of ideas.

How to call it. Pass a `problem` argument that includes:
  - the Lean decl signature,
  - the current `lean_goal` output (run lean_goal first),
  - the LaTeX proof from `.miniformalizer/current_change.md` or the manifest
    (two of the three advisors depend on it).

What to do with the verdict:
  1. `write_file` the verdict's PLAN block into the file as the proof body.
  2. Call `lean_diagnostic_messages` — only `sorry` warnings should remain
     (no type errors). If type errors, fix them first.
  3. Attack each `sorry` leaf in turn. Close trivial leaves inline
     (omega/decide/direct lemma cite). For stuck leaves you MAY call
     `brainstorm_strategies` again with just that leaf's goal — but at most
     once per leaf, to keep cost bounded.

Trivial targets (one-line `omega`, `decide`, `norm_num`, `aesop`) — do NOT
brainstorm. Just write the tactic and check.
"""

def build_brainstorm_prover(
    model: str | None = None,
    *,
    project_path: str | Path | None = None,
    max_iterations: int = 12,
    shared_toolsets: list | None = None,
    brainstorm_model: str | None = None,
    rater_model: str | None = None,
) -> LoopAgent:

    if shared_toolsets is not None:
        toolsets = list(shared_toolsets)
        manage_mcp = False
    else:
        toolsets = [lean_lsp_mcp_toolset(project_path)]
        manage_mcp = True

    fs_tools = (
        scoped_file_tools(project_path) if project_path is not None else file_tools()
    )

    prover_model = model or get_agent_model("minigauss.prover")
    brainstorm = make_brainstorm_tool(
        model=brainstorm_model or prover_model,
        rater_model=rater_model or prover_model,
        project_path=project_path,
        shared_toolsets=toolsets,
    )

    worker = Agent(
        name="BrainstormProverWorker",
        instruction=BRAINSTORM_PROVER,
        llm=build_llm(prover_model),
        tools=[
            *fs_tools,
            search_lean_explorer,
            *toolsets,
            proof_done,
            brainstorm,
        ],
        manage_mcp=manage_mcp,
    )
    return LoopAgent(
        name="BrainstormProver",
        worker=worker,
        max_iterations=max_iterations,
    )
