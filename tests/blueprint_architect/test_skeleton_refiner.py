from __future__ import annotations

from textwrap import dedent

from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
    Blueprint,
    Diagnosis,
    Node,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
    _make_refiner_validate,
    _proved_blocks,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    PROVED_MARKER,
    inject_diagnosis,
    reconcile_elided_markers,
    render_skeleton,
    split_blocks,
)

MODULE = dedent(
    """\
    import Architect

    @[blueprint (statement := /-- the def of d -/)]
    def d : Nat := 0

    @[blueprint (statement := /-- helper -/) (proof := /-- unfold `d` -/)]
    theorem helper : d = 0 := by
      have h : d = 0 := rfl
      exact h

    @[blueprint (statement := /-- target -/) (proof := /-- uses `helper` -/)]
    theorem target : d = 0 := by
      sorry_using [helper]
    """
)

def _bp() -> Blueprint:
    d = Node(label="d", lean_names=["d"], env="definition", statement_leanok=True)
    helper = Node(
        label="helper", lean_names=["helper"], env="theorem",
        has_proof=True, proof_leanok=True, statement_leanok=True,
        proof_uses=["d"],
    )
    target = Node(
        label="thm:target", lean_names=["target"], env="theorem",
        has_proof=True, proof_uses=["helper"],
    )
    return Blueprint(nodes=[d, helper, target], main_label="thm:target")

def test_skeleton_elides_only_proved_theorem():
    bp = _bp()
    skeleton = render_skeleton(MODULE, bp)
    _, blocks, order = split_blocks(skeleton)
    assert order == ["d", "helper", "target"]

    assert "have h" not in blocks["helper"]
    assert "sorry_using [d]" in blocks["helper"]
    assert PROVED_MARKER in blocks["helper"]

    assert "theorem helper : d = 0" in blocks["helper"]
    assert "proof := /-- unfold `d` -/" in blocks["helper"]

    assert "def d : Nat := 0" in blocks["d"]
    assert "sorry_using [helper]" in blocks["target"]
    assert PROVED_MARKER not in blocks["target"]

def test_skeleton_keeps_diagnosis_comments_on_unproven_nodes():
    diag = Diagnosis(status="proof_too_hard", reason="hard", suggested_lemmas=["x"])
    prelude, blocks, order = split_blocks(MODULE)
    blocks["target"] = inject_diagnosis(blocks["target"], diag, attempts=2)
    annotated = prelude + "".join(blocks[n] for n in order)
    skeleton = render_skeleton(annotated, _bp())
    _, sk_blocks, _ = split_blocks(skeleton)
    assert "-- DIAGNOSIS: proof_too_hard" in sk_blocks["target"]
    assert "-- ATTEMPTS: 2" in sk_blocks["target"]

def test_reconcile_strips_stale_marker_and_tags_rejected_node():

    skeleton = render_skeleton(MODULE, _bp())
    assert PROVED_MARKER in skeleton

    reconciled = reconcile_elided_markers(skeleton)
    _, blocks, order = split_blocks(reconciled)

    assert order == ["d", "helper", "target"]
    assert PROVED_MARKER not in reconciled
    assert "-- DIAGNOSIS: proof_too_hard" in blocks["helper"]
    assert "restated" in blocks["helper"]
    assert "sorry_using [d]" in blocks["helper"]

    assert "def d : Nat := 0" in blocks["d"]
    assert "DIAGNOSIS" not in blocks["d"]
    assert "sorry_using [helper]" in blocks["target"]

def test_reconcile_is_noop_when_no_marker_remains():

    assert reconcile_elided_markers(MODULE) == MODULE

def _gate():
    bp = _bp()
    skeleton = render_skeleton(MODULE, bp)
    proved = _proved_blocks(bp, MODULE)
    return _make_refiner_validate(skeleton, bp, proved), skeleton

def _gate_without_proof_field_requirement():
    bp = _bp()
    skeleton = render_skeleton(MODULE, bp)
    proved = _proved_blocks(bp, MODULE)
    return (
        _make_refiner_validate(
            skeleton,
            bp,
            proved,
        ),
        skeleton,
    )

def _fenced(module: str) -> str:
    return f"```lean\n{module}```"

def test_gate_accepts_echoed_skeleton():
    validate, skeleton = _gate()
    assert validate(_fenced(skeleton)) is None

def test_gate_rejects_removed_target():
    validate, skeleton = _gate()
    prelude, blocks, order = split_blocks(skeleton)
    dropped = prelude + "".join(blocks[n] for n in order if n != "target")
    problem = validate(_fenced(dropped))
    assert problem is not None and "target" in problem

def test_gate_rejects_restated_target():
    validate, skeleton = _gate()
    problem = validate(_fenced(skeleton.replace(
        "theorem target : d = 0", "theorem target : True"
    )))
    assert problem is not None and "verbatim" in problem

def test_gate_rejects_restated_proved_node():
    validate, skeleton = _gate()
    problem = validate(_fenced(skeleton.replace(
        "theorem helper : d = 0", "theorem helper : d = 1"
    )))
    assert problem is not None and "already proved" in problem

def test_gate_allows_dropping_proved_node():
    validate, skeleton = _gate()
    prelude, blocks, order = split_blocks(skeleton)
    dropped = prelude + "".join(blocks[n] for n in order if n != "helper")

    assert validate(_fenced(dropped)) is None

def test_gate_shape_checks_only_new_or_changed_nodes():
    validate, skeleton = _gate()

    bad_new = skeleton + (
        "\n@[blueprint (statement := /-- new -/)]\n"
        "theorem extra : d = 0 := by\n  sorry\n"
    )
    problem = validate(_fenced(bad_new))
    assert problem is not None and "sorry_using" in problem

    good_new = skeleton + (
        "\n@[blueprint (statement := /-- new -/)]\n"
        "theorem extra : d = 0 := by\n  sorry_using [helper]\n"
    )
    assert validate(_fenced(good_new)) is None

def test_gate_can_allow_new_nodes_without_proof_field():
    validate, skeleton = _gate_without_proof_field_requirement()
    module = skeleton + (
        "\n@[blueprint (statement := /-- new -/)]\n"
        "theorem extra : d = 0 := by\n  sorry_using [helper]\n"
    )
    assert validate(_fenced(module)) is None

def test_gate_rejects_leaked_tool_tokens():
    validate, _ = _gate()
    leaked = '{"name": "lean_compile", "arguments": {"code": "theorem x"}}'
    assert validate(leaked) is not None
