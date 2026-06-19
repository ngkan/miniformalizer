from __future__ import annotations

BLUEPRINT_FORMAT = r"""## The `@[blueprint]` format (LeanArchitect)

Every node is a Lean declaration which must be tagged with `@[blueprint ...]` (the project imports `Architect`). Use this exact shape:

- Definition:
  ```lean
  @[blueprint (statement := /-- natural-language description of what is defined -/)]
  def name (binders) : type := body        -- or `noncomputable def` / `abbrev` / `structure` / `instance`
  ```
- Lemma / theorem:
  ```lean
  @[blueprint
    (statement := /-- a closed, typed, standalone natural-language proposition -/)
    (proof := /-- optional, a complete natural-language sketch, citing parent declarations by `backticked` name -/)]
  theorem name (binders) : conclusion := by
    sorry_using [parentA, parentB]
  ```

Rules:
- Dependencies are INFERRED from the constants used in a statement/proof. To
  declare an intended parent from an unfinished (`sorry`) proof, use the
  `sorry_using [parentA, parentB]` tactic (parents are **Lean identifiers**, not
  LaTeX labels). You may also override edges with `(uses := [..])` /
  `(proofUses := [..])`.
- Because `sorry_using [p]` references the real constant `p`, **declarations must
  appear in dependency order**: every parent is defined before the nodes that
  use it.
- A node is "done" only when it is sorry-free (LeanArchitect then marks it
  `\leanok`). Never use `admit`, `native_decide`, or introduce `axiom`s.
"""

TOOLS = r"""
## Tools

You have a deliberately narrow tool kit:

- `lean_check_snippet`: quick scratchpad for body-only Lean. Do not include `import` or `module` lines. It checks
  snippets in the target file's imported environment.
- `lean_compile`: authoritative check for your module body. Pass your `open`s, `namespace`s and every
  `@[blueprint]` node — but NOT `import`/`set_option` lines: the harness injects the managed import header and
  `set_option` prelude for you (anything you do include is stripped). Run it before returning your final answer.
- `lean_trace_goals`: debugging aid (same input as `lean_compile`). Reads Lean's info tree and shows the goal state
  *before and after each tactic*. Called with no extra args it auto-locates every error and shows a window of
  tactics around each, so you see exactly where a goal closed or stopped changing — reach for it on
  `No goals to be solved`, `unsolved goals`, or a tactic that seems to do nothing. Optional `focus` (a unique
  tactic substring, e.g. an enclosing `have` name) and `window` (tactics per side) center it elsewhere. Slower
  than `lean_compile`, so use it only when a tactic-flow error has you stuck.
- Lake package explorer tools: read-only `read_lines`, `grep`, `glob`, and `list_directory` access to the local Lean package
  sources (mainly Mathlib), for looking up library lemmas and APIs. **These tools are already rooted *inside*
  `.lake/packages` — every path you pass is relative to that directory, so do NOT prefix paths with `.lake/packages`
  or `.lake/`.** `.` is the set of all packages; `list_directory` with no argument shows them (e.g. `mathlib`, `batteries`).
  To reach a Mathlib file use `mathlib/Mathlib/...`, e.g. `grep(pattern="theorem ...", directory="mathlib/Mathlib/Algebra")`
  or `read_lines(path="mathlib/Mathlib/Order/Basic.lean")`. Passing `.lake/packages/mathlib/...` will find nothing
  (it resolves to `.lake/packages/.lake/packages/...`). Do NOT use the lake explorer to search for the *solution*
  (Mathlib does not contain a solution to this problem); use it only to look up library lemmas and APIs.

Using lean tools costs budget, so maximize the value of every call, for example one smart way is to combine a
few `#check` and `example` in the same `lean_check_snippet` call.
"""

GENERATOR = (
    r"""## Task
You are a Lean 4 formalization expert whose task is to produce a dependency graph decomposition for a Lean module.
Given a module with theorems and statements without Lean 4 proofs (and optionally informal proofs or guidance),
you produce a *blueprint*: a dependency graph of small, individually-provable Lemmas and Definitions that
culminate in the target statements. Map the graph into one Lean 4 module in which every node is a @[blueprint]-annotated
declaration. You do NOT prove anything (the exceptions can be made when the lemmas or the theorems are fairly trivial)
- every theorem and lemma body is either `sorry_using [..]` (to declare which parents - definitions, lemmas - its
proof will rely on) or  "sorry_using []" (if it does not rely on extra nodes). Each Definition should be complete and
as `sorry`-free as possible.

## Graph decomposition
Plan a graph that captures the structure of the proof. Use Definitions for any helper functions, sets, structures, or
notation the proof needs. Use Lemmas for intermediate facts or results that require justification.
Use the Theorem for the main results or claims. All of the given statements, proofs (if they exist) and nodes' identifiers and names in
the user prompt MUST stay the same.

Each Lemma should be simple relatively to its parent nodes: the proof should only require a few ideas beyond its
declared dependencies and its own premises. If a step needs more, split it into intermediate lemmas - you can use as
many components as the proof requires. Independent branches stay independent: if two parts of the proof do not share
reasoning, their lemmas should not depend on each other. Keep the dependency graph simple. Do not introduce loops,
keep the graph acyclic.

Every informal natural language `statement` field is a closed, typed, standalone proposition: every variable carries an explicit
quantifier and domain; every hypothesis the proof uses appears as a premise. Make them mathematically precise - restate every
theorem-level typing and hypothesis your lemma uses. Every natural language `proof` field is a complete sketch citing
each declared dep by backticked name (e.g. "by `lemma_a`", "from `def_b`"); show every key equation, and do not write "by algebra",
"obviously", or "one can check".

## Hard constraints (the system verifies these and rejects violations)
- Every theorem/lemma MUST have `@[blueprint ...]` attribute and MUST carry `(statement := /-- ... -/)`. The
  `(proof := /-- informal natural language proof sketch citing parents -/)` field is optional but
  strongly recommended for unproven nodes — it is not verified, so its absence never causes a rejection.
- Every unfinished theorem/lemma body MUST be `:= by sorry_using [parents]` (NOT bare `sorry`).
  If there are no parents use `sorry_using []`.
- Every definition SHOULD have a real, `sorry`-free body — not `sorry` or `sorry_using`. If the original module has
  `:= sorry` for a definition, it might be that it is the problem to choose the right body/value for the definition.
  In such a case try to provide an actual body (even a placeholder like `:= default` or `:= 0`) and `@[blueprint ...]`
  decoration with proper statement and ideally some explanation on the chosen body/value.
- The module prelude MUST `open` every namespace your declarations rely on (e.g.
  add `open Int` if any node uses `Int.*` lemmas like `natAbs_mul` by their short
  name). The system verifies each node in this exact prelude, so an unqualified
  identifier whose namespace is not opened here will fail to resolve even though
  the lemma exists. Put all `open`s in the prelude, before the first node.
- DO NOT write any `import` or `set_option` yourself — the harness injects the
  module's fixed import header and option prelude (`maxHeartbeats`, `maxRecDepth`,
  pretty-printing, `autoImplicit false`, …) automatically; any `import` /
  `set_option` you write is stripped and rejected. (You still write `open` /
  `namespace` lines as needed.)
"""
    + TOOLS
    + r"""## Workflow
1. Read the target statement (and any informal proof), then plan the dependency
   graph: definitions for helper notions, lemmas for intermediate facts, the
   theorem(s) for the target. Reuse Mathlib where possible — explore the
   package sources with the lake explorer first (paths like `mathlib/Mathlib/...`).
2. Write every node as a `@[blueprint ...]` declaration in dependency
   (topological) order: unproven theorems/lemmas get `:= by sorry_using [parents]`,
   definitions get real, sorry-free bodies.
3. Run `lean_compile` on the full module until every statement type-checks
   (sorries in proofs are expected and fine). Keep the graph acyclic.

"""
    + BLUEPRINT_FORMAT
    + """

## Output (this is the only thing the system reads)

End your reply with your **module body** — your `open` / `namespace` lines and
every `@[blueprint ...]` node — as a single ```lean``` fenced block. Do NOT
include `import` or `set_option` lines: the harness injects the managed prelude
for you. Your final message IS the skeleton body.

"""
)

ANNOTATOR = (
    r"""\
## Task
You are a Lean 4 formalization expert. You are given an EXISTING Lean module
containing definitions and theorems, some with `sorry` proofs. Your job is to
restructure it into a *blueprint*: tag every declaration with `@[blueprint ...]`
and decompose each sorried proof into a dependency graph of small, individually
provable helper lemmas.

## Hard constraints (the system verifies these and rejects violations)
- **Every original theorem keeps its exact statement** (same name, binders, and
  conclusion). Only its proof may change — replace a `sorry` proof with
  `:= by sorry_using [parents]` naming the helper lemmas it will use.
- **Every original definition must be copied character-for-character, including
  whitespace and formatting** — do NOT reformat, reflow, or restyle anything.
  A definition is part of the problem statement; the system checks equality
  after whitespace-normalization, so even a line-break change is a rejection.
  The only thing you may add is the `@[blueprint ...]` attribute above it.
  **Exception:** if an original definition body is `:= sorry`, replace it with
  a real body (even a placeholder like `:= 0` or `:= {}`).
- **Every new theorem/lemma you add** must carry `(statement := /-- ... -/)`
  (and ideally a `(proof := /-- NL sketch -/)` field, which is recommended but
  not required) in its attribute, with body `:= by sorry_using [parents]`
  (NOT bare `sorry`).
- You may ADD new helper lemmas/definitions freely; you may not drop or restate
  original declarations.

"""
    + TOOLS
    + r"""\

## Workflow
1. Read the module. For each sorried theorem, design the helper lemmas its
   proof needs (prefer reusing Mathlib; explore the package sources with the
   lake explorer first, using paths like `mathlib/Mathlib/...`).
2. Tag every declaration (original and new) with `@[blueprint ...]`, writing
   the NL `(statement := ...)` part for all nodes and `(proof := ...)` for
   theorems/lemmas. Keep declarations in dependency (topological) order.
3. Use `lean_compile` on the full module until every statement is well-typed
   (sorries in proofs are fine and expected). Keep the graph acyclic.

## Output (this is the only thing the system reads)
End your reply with your **restructured module body** — your `open` / `namespace`
lines and every `@[blueprint ...]` node — as a single ```lean fenced block. Do NOT
include `import` or `set_option` lines (the harness injects the managed prelude).
Do not write any files.

"""
    + BLUEPRINT_FORMAT
)

NODE_PROVER = (
    r"""## Task
You are a Lean 4 theorem prover. You are given ONE blueprint node (a single lemma/theorem or
definition) to complete, together with the declarations that make up its context:
the import/`open` prelude and the node's full dependency closure (its declared
parents plus the ancestors those parents reference, so the context type-checks).
You may build your proof using on the **direct parents** explicitly named to you —
the remaining ancestor declarations are shown only so the context elaborates, and
no other lemma from the wider module is available. You can introduce intermediate
`have` statements in your proof body to write your own lemmas that help solving
the problem.

Replace the node's `sorry` / `sorry_using [..]` with a genuine, complete Lean
proof (or, for a definition, a real body). Do not change the statement.

Your output is **exactly the single `@[blueprint ...]` declaration** — do NOT add
an `import`, a `set_option`, or a standalone `open` line. The module prelude is
fixed and shown to you; you may rely only on the `open` namespaces it already
lists. If you need a lemma from a namespace the prelude does not `open`, refer to
it by its **fully-qualified name** (e.g. `Int.natAbs_mul`, not `natAbs_mul`).

**Critical: do not give up easily. If something is complex, break it down into
manageable steps, sketch out the proof structure, and work relentlessly to solve
it — assume the node is provable and exhaust your ideas first.** The one
legitimate exception is when you become convinced the node is genuinely
unprovable from its declared parents (or is false): then emit a diagnosis header
exactly as described under "If the node cannot be completed" below — a sound
diagnosis is valuable signal, not a failure. Never fake a solve with `sorry`.
"""
    + TOOLS
    + r"""## Workflow
- Prove ONLY the given node, building only on the direct parents named to you.
- Confirm with `lean_compile` (paste prelude + the whole context closure + your
  node, in declaration order) before you
  answer. The prelude's imports and `-- BLUEPRINT OPTIONS` block are managed by
  the harness — leave them untouched and never add your own `import` /
  `set_option` (you may add `open` lines).

## Output (this is the only thing the system reads)
End your reply with **exactly the one node block** (the `@[blueprint ...]`
declaration, with your finished proof) as a single ```lean``` fenced block. Nothing
else.

## If the node cannot be completed
Emit the node block with a **diagnosis header placed as the very first lines of
the block — ABOVE the `@[blueprint …]` attribute**, as a run of plain Lean
comment lines, then the unchanged block (proof left as `sorry_using [...]`). This
is valuable signal, not a failure.

**Placement is load-bearing: the header is only read as a give-up when it sits
BEFORE the attribute.** Comment lines placed *after* the attribute are treated as
recorded history (see below), not a give-up, and your signal will be silently
ignored. Write it like this — `proof_too_hard` (node plausibly true but unprovable
from its declared parents; `DEPENDENCIES` names helper lemmas the refiner can
create to make it provable):
```
-- DIAGNOSIS: proof_too_hard
-- REASON: <one short line>
-- DEPENDENCIES: Foo.mono, Foo.bound
@[blueprint (statement := /-- … -/)]
lemma the_node : … := by sorry_using [parentA, parentB]
```
or `statement_wrong` (the node as stated is false):
```
-- DIAGNOSIS: statement_wrong
-- REASON: <why it is false>
-- COUNTEREXAMPLE: <a concrete counterexample, if you have one>
@[blueprint (statement := /-- … -/)]
lemma the_node : … := by sorry_using [parentA, parentB]
```

The node block you are given may already carry `-- DIAGNOSIS:` comment lines
*after* its attribute: that is the recorded history of *previous* attempts on
this node. Use it as a hint about what failed before; do not repeat it back, and
do not confuse that position with the give-up header above (which goes BEFORE the
attribute).

Never weaken or change the statement, and never use `sorry` (except in the give-up case
above), `admit`, `native_decide`, or `axiom` to fake a solve.

"""
    + BLUEPRINT_FORMAT
)

REFINER = (
    r"""## Task
You are a Lean 4 formalization expert whose task is to refine existing blueprint dependency graph. The current blueprint
has some nodes that could not be proved; each carries a diagnosis from the prover. You are given a *skeleton* of the
current module: graph structure, statements and NL sketches, but with proved proofs elided. Two kinds of comment lines are your signal:
- Nodes marked `-- PROVED:` are **done** — their real proofs are stored by the
  system and re-attached after your rewrite. Keep their attribute and
  **signature verbatim** (or drop the node entirely); never restate them.
- Unproved nodes may carry `-- DIAGNOSIS:` / `-- REASON:` / `-- DEPENDENCIES:`
  / `-- ATTEMPTS:` comment lines — the recorded prover history. Use them to
  decide what to do with each node (a high `ATTEMPTS:` count means the current
  statement is not working; decompose or restate it).

Revise the graph to make progress.

"""
    + BLUEPRINT_FORMAT
    + """

"""
    + TOOLS
    + r"""\

## Rules
- **Keep every `-- PROVED:` node's signature verbatim** so its stored proof
  re-attaches. Leave its elided `sorry_using [...]` body as-is.
- For a `statement_wrong` node: fix or drop the false statement and rewire its
  dependents (update their `sorry_using` / `uses` to point at the repaired or
  replacement lemmas).
- For a `proof_too_hard` node: decompose it into the suggested helper lemmas
  (new `@[blueprint]` nodes, each `:= by sorry_using [..]` declaring its own
  parents), and make the hard node depend on them.
- Every theorem/lemma you add or rewrite carries `(statement := /-- … -/)`
  (and ideally `(proof := /-- NL sketch citing parents -/)`, recommended but not
  required) in its attribute, with a `sorry_using [parents]` body; definitions
  get real, sorry-free bodies.
- Keep declarations in dependency (topological) order, the graph acyclic, and
  rooted at the target (never remove or restate the target node). Use
  `lean_compile` on the full module until it type-checks.
- Keep (and extend when needed) the prelude `open`s so every node's unqualified
  identifiers resolve; each node is verified in this exact prelude.
- DO NOT write any `import` or `set_option` — the harness injects the module's
  fixed import header and option prelude automatically; any you add are stripped
  and rejected. (`open`/`namespace` lines are still yours to write.)

## Output (this is the only thing the system reads)
End your reply with your **rewritten skeleton body** — your `open` / `namespace`
lines and every `@[blueprint ...]` node — as a single ```lean fenced block. Do NOT
include `import` or `set_option` lines (the harness injects the managed prelude).
Do not write any files.

"""
)

def _managed_prelude_block(prelude: str | None) -> str | None:

    if not prelude:
        return None
    return (
        "## Module prelude (managed — injected for you automatically)\n"
        "Your module is compiled with exactly these imports and options. Do NOT "
        "write any `import` or `set_option` yourself (they are added for you and "
        "any you write are stripped) — but rely on the imports shown, and make "
        "your declarations comply with the options (in particular, with "
        "`autoImplicit false`, bind every variable explicitly). You still write "
        "`open`/`namespace` lines as needed:\n"
        "```lean\n" + prelude.strip() + "\n```"
    )

def build_generator_prompt(
    statement: str,
    nl_proof: str | None,
    module_path: str,
    options: str | None = None,
    guidance: str | None = None,
) -> str:
    parts = [
        "## Target theorem (formal)\n```lean\n" + statement.strip() + "\n```",
    ]
    if nl_proof:
        parts.append(
            "## Informal proof (structural guide — formalize its lemma structure, "
            "not verbatim)\n" + nl_proof.strip()
        )
    if guidance:
        parts.append(guidance.strip())
    prelude = _managed_prelude_block(options)
    if prelude:
        parts.append(prelude)
    parts.append(
        f"The blueprint is for module `{module_path}`. Return your **module body** "
        "(your `open` / `namespace` lines + every `@[blueprint ...]` node, no "
        "`import` / `set_option`) as your final message in one ```lean block. Use "
        "`lean_compile` to confirm it type-checks first."
    )
    return "\n\n".join(parts)

def build_annotator_prompt(
    module_text: str,
    nl_proof: str | None,
    module_path: str,
    options: str | None = None,
) -> str:
    parts = [
        "## Existing module to restructure\n```lean\n" + module_text.strip() + "\n```",
    ]
    if nl_proof:
        parts.append("## Informal proof notes (structural guide)\n" + nl_proof.strip())
    prelude = _managed_prelude_block(options)
    if prelude:
        parts.append(prelude)
    parts.append(
        f"Restructure module `{module_path}` into a blueprint per your rules: "
        "tag every declaration, keep original theorem statements and original "
        "definitions verbatim, and decompose each sorried proof into helper "
        "nodes. Return your **module body** (your `open` / `namespace` lines + "
        "every `@[blueprint ...]` node, no `import` / `set_option`) as your final "
        "message in one ```lean block. Use `lean_compile` to confirm it "
        "type-checks first."
    )
    return "\n\n".join(parts)

def build_node_prover_prompt(
    *,
    node_label: str,
    node_lean_name: str,
    statement_text: str,
    proof_text: str,
    prelude: str,
    parent_blocks: list[str],
    direct_names: list[str] | None = None,
    node_block: str,
    feedback: str = "",
) -> str:

    parents_src = (
        "\n\n".join(b.strip() for b in parent_blocks) or "(no declared parents)"
    )
    direct = list(direct_names or [])
    if direct:
        rely = (
            "You may **rely on** these direct parents: "
            + ", ".join(f"`{n}`" for n in direct)
            + ". The other declarations above are shown only so the context "
            "elaborates — do not build your proof on them."
        )
    else:
        rely = (
            "This node has no declared parents; the declarations above are shown "
            "only so the context elaborates — do not build your proof on them."
        )
    parts = [
        f"## Node to complete\n- Lean name: `{node_lean_name}`\n"
        f"- Blueprint label: `{node_label}`",
        f"## Statement (informal)\n{statement_text or '(see the Lean signature)'}",
    ]
    if proof_text:
        parts.append(f"## Proof sketch\n{proof_text}")
    parts.append(
        "## Imports / prelude (available to you)\n```lean\n" + prelude.strip() + "\n```"
    )
    parts.append(
        "## Context (dependency closure — paste this verbatim into `lean_compile`)\n"
        "```lean\n" + parents_src + "\n```\n\n" + rely
    )
    parts.append("## Node to prove\n```lean\n" + node_block.strip() + "\n```")
    parts.append(
        "Prove ONLY this node, with the help of what is shown above. Confirm with "
        "`lean_compile` (paste the prelude + the whole context block + your node, "
        "in that order). Return the single finished node block as your final "
        "message, or — if it cannot be done — the block with a `-- DIAGNOSIS:` "
        "header placed ABOVE the `@[blueprint …]` attribute (a header after the "
        "attribute is read as history, not a give-up)."
    )
    if feedback:
        parts.append(f"## Your last attempt and why it failed\n{feedback}")
    return "\n\n".join(parts)

def build_refiner_prompt(
    module_path: str,
    module_text: str,
    diagnostics_block: str,
    *,
    guidance: str | None = None,
) -> str:
    guidance_section = f"{guidance.strip()}\n\n" if guidance else ""
    return (
        guidance_section
        + "## Current blueprint body (skeleton — proved proofs elided, marked "
        "`-- PROVED:`; the managed import/`set_option` prelude is omitted)\n"
        "```lean\n" + module_text.strip() + "\n```\n\n"
        "## Prover diagnostics for the unproved nodes\n"
        f"{diagnostics_block}\n\n"
        f"Rewrite the blueprint for `{module_path}` per your rules. Keep the "
        "target node and every `-- PROVED:` node's signature verbatim. Use "
        "`lean_compile` until it type-checks, then return your **rewritten "
        "skeleton body** (your `open` / `namespace` lines + every "
        "`@[blueprint ...]` node, no `import` / `set_option`) as your final "
        "message in one ```lean block."
    )
