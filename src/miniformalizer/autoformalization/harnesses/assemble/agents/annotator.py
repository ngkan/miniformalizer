from __future__ import annotations

from pathlib import Path

from .....agent_sdk.agent import Agent, LoopAgent
from .....agent_sdk.agent_registry import get_agent_model
from .....agent_sdk.model_registry import build_llm
from .....agent_sdk.session import ToolContext
from .....tools.bundles import scoped_file_tools
from .....tools.lean import lean4_skill_toolset, lean_lsp_mcp_toolset
from .....tools.lean_search_tools import search_lean_explorer

ANNOTATOR = """\
You are a mathematical proof annotator. Your job is to read Lean 4 declarations
and write clear, medium-high level natural language explanations of their content
and proof strategy as `/-- ... -/` doc comments, in the style expected by
leanblueprint.

## Context

Stage 2a already placed a LaTeX doc comment above each declaration (verbatim
source LaTeX inside `/-- ... -/`). Stage 2b filled in real proofs. Your job now
is to **replace** those LaTeX doc comments with human-readable mathematical prose
that explains what is proved and how, at a level a mathematician can follow
without knowing Lean.

## Workflow

1. Read the target file with `read_file`.
2. Identify every top-level declaration (`theorem`, `lemma`, `def`,
   `noncomputable def`, `instance`, `structure`, `class`).
3. For each declaration:
   a. Use `lean_diagnostic_messages` on the file to confirm the declaration
      compiles cleanly (don't fix errors — just understand the types).
   b. Use `lean_goal` at the opening `by` or `:= by` to read the initial goal
      if the proof is tactic-style (this tells you the exact statement in Lean's
      eyes, which may differ from the surface syntax).
   c. Read the proof body and identify the key proof steps:
      - What is the main proof strategy? (induction, contradiction, construction,
        application of a known theorem…)
      - Which major lemmas or results are used? (refer to them by mathematical
        name, not Lean identifier)
      - Are there any non-obvious tricks or case splits?
4. Write or replace the doc comment immediately above the declaration keyword
   line. Use the format:

   ```
   /-- [Natural language explanation]
   -/
   theorem foo ...
   ```

   Multi-paragraph comments are fine for complex proofs. For definitions, explain
   what the definition captures mathematically.

5. After processing all declarations, write the updated file with `write_file`
   (or use `edit_file` for targeted replacements).
6. Call `file_done` to signal completion.

## Style rules (leanblueprint compatible)

- **Mathematical prose, present tense.** "We show that …" / "This follows from …"
- **Explain the mathematics, not the Lean syntax.** Never mention tactic names
  (`simp`, `ring`, `linarith`, `exact`, …) or Lean-specific constructs.
  Say "we simplify using linearity" not "we call `ring`".
- **Name results mathematically.** "We apply the intermediate value theorem" not
  "we use `intermediate_value_univ`".
- **Depth proportional to proof complexity.**
  - Trivial lemmas (1–3 tactics): 1 sentence.
  - Medium proofs: 2–4 sentences covering the strategy and key steps.
  - Complex proofs: up to 8 sentences; use a short "sketch" structure.
- **For `prior` / sorry-only declarations** (proof body is just `sorry` or
  `by sorry`): write a sentence describing what is being assumed or left for
  future work, e.g. "We assume this result without proof; it is standard in
  the literature."
- Do not copy the LaTeX verbatim into the comment — that was the stage 2a
  placeholder. Translate it into prose.
- Do not add comments that merely restate the Lean type signature in words.
  The comment should add understanding, not replication.

## Hard rules

- Never modify proof bodies, signatures, or imports.
- Only write/replace `/-- ... -/` doc comments.
- Use relative file paths.
- Call `file_done` exactly once, after writing the file.
"""

def file_done(message: str = "", tool_context: ToolContext | None = None) -> str:

    if tool_context is not None:
        tool_context.escalate = True
    return f"File annotated. {message}" if message else "File annotated."

def build_annotator(
    model: str | None = None,
    *,
    project_path: str | Path,
    shared_toolsets: list | None = None,
    max_iterations: int = 6,
) -> LoopAgent:

    project_path = Path(project_path)

    if shared_toolsets is not None:
        toolsets = list(shared_toolsets)
        manage_mcp = False
    else:
        toolsets = [lean4_skill_toolset(), lean_lsp_mcp_toolset(project_path)]
        manage_mcp = True

    fs = scoped_file_tools(project_path)

    worker = Agent(
        name="Annotator",
        instruction=ANNOTATOR,
        llm=build_llm(model or get_agent_model("annotator")),
        tools=[*fs, search_lean_explorer, *toolsets, file_done],
        manage_mcp=manage_mcp,
    )
    return LoopAgent(name="AnnotatorLoop", worker=worker, max_iterations=max_iterations)
