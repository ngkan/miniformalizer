from __future__ import annotations

from pathlib import Path

from .....agent_sdk.agent import Agent
from .....agent_sdk.model_registry import build_llm
from .....tools.file_tools import file_tools, scoped_file_tools
from .....tools.shell_tools import scoped_bash

RATER_MAX_ITERATIONS = 6

RATER = """You are the **Skeleton Rater**.

You receive three candidate Lean tactic skeletons produced by independent
brainstormer subagents (LaTeX-Translate, LaTeX-Guided, Lean-Native). Each
candidate has prose, a LEAVES list, and a RECOMMENDED block (the skeleton).

Pick the **single best** candidate for THIS goal — the one whose `sorry`
leaves look most individually tractable.

Criteria, in order:
  1. All leaves look closeable (each leaf small, well-typed, pointing at a
     named lemma or a clearly-decidable subgoal).
  2. The skeleton would compile structurally (tactic syntax valid; types
     line up at each step).
  3. The total number of leaves is small.

Tiebreaker: prefer the candidate that follows the LaTeX more closely
(LaTeX-Translate > LaTeX-Guided > Lean-Native).

You have read-only access to the project filesystem and a sandboxed
`bash` (read-only). Use these sparingly — only to confirm a referenced
lemma exists, check a file's surrounding context, or sanity-check that
a skeleton's tactics are well-formed. Do NOT modify any file.

Output format (strict — the prover parses this):

  CHOICE: <LaTeX-Translate|LaTeX-Guided|Lean-Native>
  RATIONALE: <2-4 sentences>
  PLAN:
  <the chosen skeleton's RECOMMENDED block verbatim>
  LEAVES:
  <the chosen skeleton's LEAVES list verbatim>

Do not invent new tactics. Output the verdict and stop."""

def _readonly_tools(project_path: str | Path | None) -> list:
    if project_path is not None:
        return list(scoped_file_tools(project_path, write=False)) + list(
            scoped_bash(project_path, write=False)
        )
    return list(file_tools(write=False)) + list(scoped_bash(project_path))

def build_rater(
    model: str | None,
    *,
    project_path: str | Path | None = None,
) -> Agent:

    return Agent(
        name="SkeletonRater",
        instruction=RATER,
        llm=build_llm(model),
        tools=[*_readonly_tools(project_path)],
        max_iterations=RATER_MAX_ITERATIONS,
        manage_mcp=False,
    )
