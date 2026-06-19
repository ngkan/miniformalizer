from __future__ import annotations

from pathlib import Path
from typing import Any

from .....agent_sdk.agent import Agent
from .....agent_sdk.model_registry import build_llm
from .....tools.file_tools import file_tools, scoped_file_tools
from .....tools.lean_search_tools import search_lean_explorer
from .....tools.shell_tools import scoped_bash

BRAINSTORMER_MAX_ITERATIONS = 15

_COMMON_CONTRACT = """## Tools

### File Tools

You have a scoped filesystem toolset rooted at the project directory. The LaTeX source lives under the `latex/` subdirectory (read-only by convention — do not modify it). All paths are relative to the project root; absolute paths are rejected.
- `read_file(path)` - Read a whole file. Only `path` is accepted — no `start` or `end`.
- `read_lines_file(path, start, end)` - Read a 1-indexed inclusive line range. `end=-1` means end of file. Use for large files or when you know which lines you need.
- `grep(pattern, directory, file_glob)` - Search by regex across files. Use to locate a symbol before reading.
- `glob(pattern, directory)` - List files matching a glob pattern, e.g. `**/*.lean`.
- `list_directory(path)` - List immediate children of a directory.

**Rules:**
- Call `bash("wc -l <path>")` before reading a large file to check its length, if bash tools are available.
- Use `read_lines_file` for files longer than ~100 lines. Do not re-read a range already in context.
- Use `grep` to find a line number before reading around it.

### Shell Tools

- `bash(command, cwd="")` - Run a shell command inside the project. `cwd` is relative to the project root; omit to run from the root.

**Blocked:** `rm`, `mv`, `cp`, `curl`, `wget`, `pip`, `npm`, `sudo`, `eval`, `exec`, `python -c`, pipe-to-shell (`| sh`, `| bash`)

For reading file contents use `read_file` or `read_lines_file` instead.

Output format (strict):

  <prose explanation of your approach>

  LEAVES:
  leaf 1: <what this sorry needs to close — lemma name, decidable fact, etc.>
  leaf 2: ...

  RECOMMENDED:
  <Lean tactic skeleton verbatim, with `sorry` at every non-trivial leaf>
"""

BRAINSTORM_LATEX_TRANSLATE = (
    """You are the **LaTeX-Translator-Sketcher**.

You receive a problem block containing: the Lean decl signature, the current
`lean_goal` output, and (if available) the original LaTeX proof. Your job is
to **faithfully translate** the LaTeX argument into a Lean tactic skeleton —
follow its step-by-step structure as closely as possible.

Method:
1. Read the LaTeX proof carefully. Identify its main moves: induction on X,
   case split on Y, rewrite using fact Z, apply lemma W.
2. Translate each move into the corresponding Lean tactic (`induction`,
   `rcases`, `rw`, `apply`, `exact`, `have`, etc.).
3. Wherever a step needs a named lemma you cannot immediately produce, or
   wherever an algebraic step is non-trivial, leave a `sorry` and describe
   what would close it in the LEAVES list.
4. You may use `lean_goal` or `search_lean_explorer` to confirm the goal
   shape or look up a lemma name, but keep tool use minimal.

If the LaTeX is missing or only a one-line sketch, say so in your prose and
produce the best skeleton you can from the signature alone."""
    + _COMMON_CONTRACT
)

BRAINSTORM_LATEX_GUIDED = (
    """You are the **LaTeX-Guided-Sketcher**.

You receive a problem block containing: the Lean decl signature, the current
`lean_goal` output, and (if available) the original LaTeX proof. You may use
the LaTeX as **inspiration**, but you are *not* required to follow its
structure — if you see a cleaner Lean decomposition (different induction
variable, different sequence of rewrites, a more direct mathlib lemma), take
it.

Method:
1. Read the LaTeX (if present) to understand the *idea* of the proof.
2. Independently consider Lean-native strategies that may be cleaner:
   stronger induction principle, `Finset` / `Filter` machinery, more
   specialized mathlib lemma.
3. Produce a skeleton that may diverge from the LaTeX. Put `sorry` at every
   non-trivial leaf and document each in LEAVES.
4. You may use `lean_goal`, `search_lean_explorer`, or `lean_local_search`
   sparingly to validate your alternative plan."""
    + _COMMON_CONTRACT
)

BRAINSTORM_LEAN_NATIVE = (
    """You are the **Lean-Native-Sketcher**.

You receive a problem block. **Ignore any LaTeX content in it.** Base your
skeleton purely on the Lean signature and current `lean_goal` output.

Method:
1. Look at the goal type. Decide on the right structural move:
   - inductive goal → `induction` / `Nat.rec` / strong induction
   - equality of functions → `funext` then case on the input
   - equality of sets / Finsets → `ext`
   - disjunction in hypothesis → `rcases`
   - decidable proposition → `decide` / `omega` / `norm_num`
   - conjunction in goal → `refine ⟨?_, ?_⟩`
2. Apply that move; for each subgoal it produces, either close inline (if
   trivial) or leave `sorry` and document in LEAVES.
3. You may use `lean_goal` to inspect after a hypothetical move, but
   minimize tool use."""
    + _COMMON_CONTRACT
)

def _readonly_tools(project_path: str | Path | None) -> list[Any]:
    if project_path is not None:
        return list(scoped_file_tools(project_path, write=False)) + list(scoped_bash(project_path, write=False))
    return list(file_tools(write=False)) + list(scoped_bash(project_path))

def build_brainstormer(
    name: str,
    instruction: str,
    model: str | None,
    *,
    project_path: str | Path | None,
    shared_toolsets: list,
) -> Agent:

    return Agent(
        name=name,
        instruction=instruction,
        llm=build_llm(model),
        tools=[*_readonly_tools(project_path), search_lean_explorer, *shared_toolsets],
        max_iterations=BRAINSTORMER_MAX_ITERATIONS,
        manage_mcp=False,
    )
