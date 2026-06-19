from __future__ import annotations

from textwrap import dedent

from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
    Blueprint,
    Node,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
    _extract_lean,
    _goal_reached,
    _parse_diagnosis_header,
    _restricted_context,
)

def _thm(label: str, *, proven: bool, proof_uses: list[str] | None = None) -> Node:

    return Node(
        label=label,
        lean_names=[label],
        env="theorem",
        statement_leanok=True,
        has_proof=True,
        proof_leanok=proven,
        proof_uses=proof_uses or [],
    )

def test_goal_main_false_when_reachable_dep_unproven():

    main = _thm("main", proven=True, proof_uses=["helper"])
    helper = _thm("helper", proven=False)
    bp = Blueprint(nodes=[helper, main], main_label="main")
    assert main.is_proven is True
    assert _goal_reached(bp, "main") is False

def test_goal_main_true_when_closure_proven():
    main = _thm("main", proven=True, proof_uses=["helper"])
    helper = _thm("helper", proven=True)
    bp = Blueprint(nodes=[helper, main], main_label="main")
    assert _goal_reached(bp, "main") is True

def test_goal_main_ignores_unreachable_unproven_node():

    main = _thm("main", proven=True)
    orphan = _thm("orphan", proven=False)
    bp = Blueprint(nodes=[main, orphan], main_label="main")
    assert _goal_reached(bp, "main") is True

def test_goal_main_false_when_label_missing():

    other = _thm("other", proven=True)
    bp = Blueprint(nodes=[other], main_label="putnam_target")
    assert _goal_reached(bp, "main") is False

def test_goal_all_requires_every_node_proven():
    main = _thm("main", proven=True, proof_uses=["helper"])
    helper = _thm("helper", proven=False)
    bp = Blueprint(nodes=[helper, main], main_label="main")
    assert _goal_reached(bp, "all") is False
    helper.proof_leanok = True
    assert _goal_reached(bp, "all") is True

def test_extract_lean_picks_last_fenced_block():
    text = "Here is some chatter.\n```lean\ntheorem foo : True := by trivial\n```\nDone."
    assert _extract_lean(text) == "theorem foo : True := by trivial"

def test_extract_lean_prefers_last_block():
    text = "```lean\nfirst\n```\nthen\n```lean\nsecond\n```"
    assert _extract_lean(text) == "second"

def test_extract_lean_plain_fence_without_language():
    text = "```\nexample : True := trivial\n```"
    assert _extract_lean(text) == "example : True := trivial"

def test_extract_lean_no_fence_returns_stripped():
    assert _extract_lean("  theorem t : True := by trivial  ") == "theorem t : True := by trivial"

def test_parse_diagnosis_none_when_absent():
    block = "@[blueprint] theorem foo : True := by trivial"
    diag, rest = _parse_diagnosis_header(block)
    assert diag is None
    assert rest == block

def test_parse_diagnosis_proof_too_hard_with_lemmas():
    block = dedent(
        """\
        -- DIAGNOSIS: proof_too_hard
        -- REASON: needs a monotonicity lemma
        -- LEMMAS: Foo.mono, Foo.bound
        @[blueprint] theorem foo : True := by sorry"""
    )
    diag, rest = _parse_diagnosis_header(block)
    assert diag is not None
    assert diag.status == "proof_too_hard"
    assert diag.reason == "needs a monotonicity lemma"
    assert diag.suggested_lemmas == ["Foo.mono", "Foo.bound"]
    assert rest.startswith("@[blueprint]")
    assert "DIAGNOSIS" not in rest

def test_parse_diagnosis_statement_wrong_with_counterexample():
    block = dedent(
        """\
        -- DIAGNOSIS: statement_wrong
        -- REASON: false for n = 0
        -- COUNTEREXAMPLE: n = 0
        @[blueprint] theorem bar : False := by sorry"""
    )
    diag, rest = _parse_diagnosis_header(block)
    assert diag is not None
    assert diag.status == "statement_wrong"
    assert diag.counterexample == "n = 0"
    assert rest.startswith("@[blueprint]")

def test_restricted_context_exposes_only_declared_parents():
    module = dedent(
        """\
        import Mathlib
        import Architect

        @[blueprint (statement := /-- parent -/)]
        theorem parent : True := by trivial

        @[blueprint (statement := /-- unrelated -/)]
        theorem sibling : True := by trivial

        @[blueprint (statement := /-- target -/) (proof := /-- uses parent -/)]
        theorem target : True := by
          sorry_using [parent]
        """
    )
    bp = Blueprint.from_artifacts([])

    from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
        Node,
    )

    node = Node(
        label="target",
        lean_names=["target"],
        env="theorem",
        has_proof=True,
        proof_uses=["parent"],
    )
    parent = Node(label="parent", lean_names=["parent"], env="theorem")
    bp = Blueprint(nodes=[parent, node])

    prelude, parent_blocks, direct_names, node_block = _restricted_context(
        bp, node, "target", module
    )
    assert "import Mathlib" in prelude
    assert "import Architect" in prelude

    joined = "\n".join(parent_blocks)
    assert "theorem parent" in joined
    assert "sibling" not in joined
    assert direct_names == ["parent"]
    assert "theorem target" in node_block

def test_restricted_context_includes_transitive_ancestors():

    from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
        Node,
    )

    module = dedent(
        """\
        import Mathlib

        @[blueprint (statement := /-- grandparent -/)]
        def d (n : ℕ) : ℤ := 4 * n + 1

        @[blueprint (statement := /-- parent uses d -/)]
        def a (n : ℕ) : ℤ := d n + 1

        @[blueprint (statement := /-- target uses a -/)]
        theorem target : a 0 = 2 := by
          sorry_using [a]
        """
    )
    d = Node(label="d", lean_names=["d"], env="def")
    a = Node(label="a", lean_names=["a"], env="def", statement_uses=["d"])
    target = Node(
        label="target",
        lean_names=["target"],
        env="theorem",
        has_proof=True,
        proof_uses=["a"],
    )
    bp = Blueprint(nodes=[d, a, target])

    _, context_blocks, direct_names, _ = _restricted_context(
        bp, target, "target", module
    )
    joined = "\n".join(context_blocks)

    assert "def d" in joined
    assert "def a" in joined
    assert direct_names == ["a"]

    assert joined.index("def d") < joined.index("def a")

def test_restricted_context_emits_in_topological_order():

    from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
        Node,
    )

    module = dedent(
        """\
        import Mathlib

        @[blueprint (statement := /-- parent uses d -/)]
        def a (n : ℕ) : ℤ := d n + 1

        @[blueprint (statement := /-- grandparent -/)]
        def d (n : ℕ) : ℤ := 4 * n + 1

        @[blueprint (statement := /-- target uses a -/)]
        theorem target : a 0 = 2 := by
          sorry_using [a]
        """
    )
    a = Node(label="a", lean_names=["a"], env="def", statement_uses=["d"])
    d = Node(label="d", lean_names=["d"], env="def")
    target = Node(
        label="target",
        lean_names=["target"],
        env="theorem",
        has_proof=True,
        proof_uses=["a"],
    )

    bp = Blueprint(nodes=[a, d, target])

    _, context_blocks, _, _ = _restricted_context(bp, target, "target", module)
    joined = "\n".join(context_blocks)

    assert joined.index("def d") < joined.index("def a")
