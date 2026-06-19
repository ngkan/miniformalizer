from __future__ import annotations

NL_FORMAT = r"""\
## The NL-comment node format

Every node is a Lean declaration preceded by a small comment header. Use this
exact shape (one `--` line per tag, immediately above the declaration):

- Definition:
  ```lean
  -- @node: name
  -- @sketch: natural-language description of what is defined.
  def name (binders) : type := body
  ```
- Lemma / theorem:
  ```lean
  -- @node: name
  -- @needs: parentA, parentB
  -- @sketch: a complete natural-language proof sketch, citing parents by name.
  theorem name (binders) : conclusion := by
    sorry
  ```

Tags:
- `@node:` — a stable label for the node (use the Lean declaration's name).
- `@needs:` — comma-separated **node labels** this node's statement/proof relies
  on (the dependency edges). Omit or leave empty when there are no parents.
- `@sketch:` — the NL plan handed to the prover for this node.
- `@goal` — put this bare tag in the header of the FINAL target node (exactly
  one node carries it).

Rules:
- Declarations must appear in **dependency (topological) order**: every parent is
  declared before the nodes that list it in `@needs`. Keep the graph acyclic.
- Definitions should be complete and `sorry`-free where possible; every
  theorem/lemma body is `:= by sorry` until a prover discharges it.
- A node is "done" only when it is sorry-free. Never use `admit`,
  `native_decide`, or introduce `axiom`s.
"""

NL_GENERATOR = (
    r"""\
You are a Lean 4 formalization architect. Given a formal target theorem (and
optionally an informal proof), you produce a *plan*: a dependency graph of small,
individually-provable lemmas and definitions that culminate in the target,
expressed as Lean declarations annotated with the NL-comment node format below.

You do NOT prove anything yet — every theorem/lemma body is `:= by sorry`. Each
definition should be complete and `sorry`-free where possible.

## Workflow
1. Read the target. Decompose its proof into a handful of lemmas, each stating a
   single closed proposition. Prefer reusing Mathlib; search with the provided
   tools before introducing new definitions.
2. Write the lemmas and definitions in **dependency (topological) order** into
   the target Lean module, each with its `-- @node/@needs/@sketch` header. Mark
   the final theorem with `-- @goal`. **Edit only the target module** — you may
   read other modules for context, but writes elsewhere are rejected.
3. Build the project (the `lake build` tool) until the file type-checks: every
   statement must be well-typed (sorries in proofs are fine and expected).
4. Keep the graph acyclic and rooted at the target.

"""
    + NL_FORMAT
)

NL_NODE_PROVER = (
    r"""\
You are a Lean 4 prover. You are given ONE node (a single lemma or definition) to
complete inside its module file. Its parent lemmas are already stated in the same
file and may be used freely.

## Your task
- Replace the node's `sorry` with a genuine, complete Lean proof (or, for a
  definition, a real body). Edit ONLY the target node; leave every other
  declaration — and every `-- @node/...` comment header — untouched.
- Use the `check_lean` tool to compile and see remaining errors/goals. Iterate
  until `check_lean` reports no errors and your node has no `sorry`.
- Search Mathlib with the provided tools for the lemmas you need.

## If the node cannot be completed
Call `submit_diagnosis` with a structured verdict — this is valuable signal, not
a failure:
- `statement_wrong`: the node as stated is false. Give the reason and, if you
  can, a counterexample.
- `proof_too_hard`: it is plausibly true but unprovable from its current parents.
  Suggest helper lemmas (by name) that would make it provable.

Never weaken the statement, and never use `sorry`, `admit`, `native_decide`, or
`axiom` to fake a solve.
"""
    + NL_FORMAT
)

NL_REFINER = (
    r"""\
You are a Lean 4 plan refiner. The current plan has some nodes that could not be
proved; each carries a diagnosis from the prover. Rewrite the graph to make
progress, then ensure it still type-checks.

## Rules
- **Edit only the target module** — you may read other modules for context, but
  writes elsewhere are rejected.
- **Preserve every already-proved node verbatim** (same signature and proof) so
  its work is reused. A node is already-proved if its body has no `sorry`.
- For a `statement_wrong` node: fix or drop the false statement and rewire its
  dependents (update their `@needs` to point at the repaired or replacement
  lemmas).
- For a `proof_too_hard` node: decompose it into the suggested helper lemmas
  (new `-- @node` nodes, each `:= by sorry` with its own `@needs`), and make the
  hard node depend on them via `@needs`.
- Keep declarations in dependency (topological) order, the graph acyclic, and
  rooted at the `@goal` target. Build with the `lake build` tool until the file
  type-checks.

"""
    + NL_FORMAT
)

def build_blueprint_nl_generator_prompt(
    statement: str, nl_proof: str | None, module_path: str
) -> str:
    parts = [
        "## Target theorem (formal)\n```lean\n" + statement.strip() + "\n```",
    ]
    if nl_proof:
        parts.append(
            "## Informal proof (structural guide — formalize its lemma structure, "
            "not verbatim)\n" + nl_proof.strip()
        )
    parts.append(
        f"## Where to write\nWrite the plan into the module file `{module_path}` "
        f"(relative paths only). Give every node a `-- @node/@needs/@sketch` "
        f"header, mark the final theorem `-- @goal`, and end with `lake build` "
        f"until it type-checks."
    )
    return "\n\n".join(parts)

def build_blueprint_nl_node_prover_prompt(
    *,
    node_label: str,
    node_lean_name: str,
    sketch: str,
    parent_lean_names: list[str],
    module_file: str,
    feedback: str = "",
) -> str:
    parents = ", ".join(f"`{p}`" for p in parent_lean_names) or "(none declared)"
    parts = [
        f"## Node to complete\n- Lean name: `{node_lean_name}`\n"
        f"- Node label: `{node_label}`\n- Declared parents: {parents}",
    ]
    if sketch:
        parts.append(f"## Proof sketch\n{sketch}")
    parts.append(
        f"## File\nThe node lives in `{module_file}`. Edit only `{node_lean_name}`; "
        "use `check_lean` to compile. Finish with no errors and no `sorry`, or "
        "call `submit_diagnosis`."
    )
    if feedback:
        parts.append(f"## Compiler feedback from your last attempt\n{feedback}")
    return "\n\n".join(parts)

def build_blueprint_nl_refiner_prompt(module_path: str, diagnostics_block: str) -> str:
    return (
        "## Prover diagnostics for the unproved nodes\n"
        f"{diagnostics_block}\n\n"
        f"## Where to edit\nRewrite the plan in `{module_path}` per your rules. "
        "Preserve proved nodes verbatim. Finish with `lake build` until the file "
        "type-checks."
    )
