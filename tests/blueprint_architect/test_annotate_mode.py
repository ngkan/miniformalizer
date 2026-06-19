from __future__ import annotations

import asyncio
from textwrap import dedent

from miniformalizer.agent_sdk.events import Final
from miniformalizer.agent_sdk.session import Session
from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
    Blueprint,
    Diagnosis,
    Node,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
    _flagged_specs,
    _generate_blueprint,
    _goal_reached,
    _make_refiner_validate,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    inject_diagnosis,
    module_decl_specs,
    pinned_spec_problems,
    split_blocks,
)

from test_gating import FakeAgent, StubProject, _good_graph

PLAIN_MODULE = dedent(
    """\
    import Mathlib

    namespace Demo

    /-- the def of foo (a lemma-free description) -/
    def foo (n : Nat := 0) : Nat := n + 1

    /-- foo is positive -/
    theorem foo_pos (n : Nat) : 0 < foo n := by
      sorry

    end Demo
    """
)

ANNOTATED = dedent(
    """\
    import Mathlib
    import Architect

    namespace Demo

    @[blueprint (statement := /-- the def of foo -/)]
    def foo (n : Nat := 0) : Nat := n + 1

    @[blueprint (statement := /-- succ is positive -/) (proof := /-- simp -/)]
    theorem succ_pos' (n : Nat) : 0 < n + 1 := by
      sorry_using []

    @[blueprint (statement := /-- foo is positive -/) (proof := /-- via `succ_pos'` -/)]
    theorem foo_pos (n : Nat) : 0 < foo n := by
      sorry_using [succ_pos']

    end Demo
    """
)

def test_module_decl_specs_extracts_both_kinds():
    specs = module_decl_specs(PLAIN_MODULE)
    assert [(s.kind, s.name) for s in specs] == [("def", "foo"), ("theorem", "foo_pos")]
    foo, foo_pos = specs

    assert foo.signature == "def foo(n:Nat:=0):Nat"
    assert foo.pin == "def foo(n:Nat:=0):Nat:=n+1"

    assert foo_pos.pin == "theorem foo_pos(n:Nat):0<foo n"
    assert "sorry" not in foo_pos.pin

def test_module_decl_specs_ignores_keywords_in_comments():

    assert len(module_decl_specs(PLAIN_MODULE)) == 2

def test_sorry_bodied_def_is_a_placeholder_pinned_by_signature():

    module = (
        "noncomputable abbrev sol : Real × Real := sorry\n"
        "theorem t (a b : Real) : (a, b) = sol := sorry\n"
    )
    sol, t = module_decl_specs(module)
    assert (sol.kind, sol.name) == ("placeholder", "sol")

    assert sol.pin == "noncomputable abbrev sol:Real×Real"
    assert t.kind == "theorem"

def test_modifier_attaches_to_its_own_decl_not_the_previous():
    from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
        pinned_spec_problems,
    )

    specs = module_decl_specs(
        "def a : Nat := 1\nnoncomputable abbrev sol : Nat := sorry\n"
    )
    a = next(s for s in specs if s.name == "a")
    sol = next(s for s in specs if s.name == "sol")
    assert a.full_norm == "def a:Nat:=1"
    assert sol.signature == "noncomputable abbrev sol:Nat"

    probs = pinned_spec_problems(
        specs, "def a : Nat := 1\nnoncomputable abbrev sol : Nat := 7\n"
    )
    assert not any("`a`" in p for p in probs)

def test_placeholder_body_may_be_filled_but_not_retyped():
    from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
        pinned_spec_problems,
    )

    specs = module_decl_specs("noncomputable abbrev sol : Real × Real := sorry\n")

    assert (
        pinned_spec_problems(
            specs, "noncomputable abbrev sol : Real × Real := (1, 2)\n"
        )
        == []
    )

    problems = pinned_spec_problems(
        specs, "noncomputable abbrev sol : Real := 1\n"
    )
    assert any("placeholder `sol`" in p for p in problems)

def test_pins_satisfied_by_annotated_superset():
    specs = module_decl_specs(PLAIN_MODULE)
    assert pinned_spec_problems(specs, ANNOTATED) == []

def test_pins_catch_dropped_theorem():
    specs = module_decl_specs(PLAIN_MODULE)
    pruned = ANNOTATED.replace(
        "@[blueprint (statement := /-- foo is positive -/) (proof := /-- via `succ_pos'` -/)]\n"
        "theorem foo_pos (n : Nat) : 0 < foo n := by\n  sorry_using [succ_pos']\n",
        "",
    )
    problems = pinned_spec_problems(specs, pruned)
    assert any("foo_pos" in p for p in problems)

def test_pins_catch_restated_theorem():
    specs = module_decl_specs(PLAIN_MODULE)
    weakened = ANNOTATED.replace("0 < foo n", "0 ≤ foo n")
    problems = pinned_spec_problems(specs, weakened)
    assert any("foo_pos" in p and "exact statement" in p for p in problems)

def test_pins_catch_changed_def_body():
    specs = module_decl_specs(PLAIN_MODULE)
    tweaked = ANNOTATED.replace("def foo (n : Nat := 0) : Nat := n + 1",
                                "def foo (n : Nat := 0) : Nat := n + 2")
    problems = pinned_spec_problems(specs, tweaked)
    assert any("foo" in p and "verbatim" in p for p in problems)

def test_pins_ignore_attribute_differences():

    specs = module_decl_specs(PLAIN_MODULE)
    assert pinned_spec_problems(specs, PLAIN_MODULE) == []

def _graph(*proven: bool) -> Blueprint:
    nodes = [
        Node(
            label=f"n{i}", lean_names=[f"n{i}"], env="theorem",
            has_proof=True, proof_leanok=ok, statement_leanok=True,
        )
        for i, ok in enumerate(proven)
    ]
    return Blueprint(nodes=nodes, main_label="n0")

def test_goal_main_vs_all():
    partial = _graph(True, False)
    assert _goal_reached(partial, "main")
    assert not _goal_reached(partial, "all")
    done = _graph(True, True)
    assert _goal_reached(done, "all")

def test_refiner_gate_rejects_restating_pinned_spec():
    specs = module_decl_specs(PLAIN_MODULE)
    bp = Blueprint(nodes=[], main_label=None)
    validate = _make_refiner_validate(
        ANNOTATED, bp, proved={}, pinned=specs, goal="all"
    )
    weakened = ANNOTATED.replace("0 < foo n", "0 ≤ foo n")
    problem = validate(f"```lean\n{weakened}```")
    assert problem is not None and "foo_pos" in problem

    assert validate(f"```lean\n{ANNOTATED}```") is None

def test_refiner_gate_goal_all_allows_dropping_unpinned_node():
    specs = module_decl_specs(PLAIN_MODULE)
    bp = Blueprint(nodes=[], main_label=None)
    validate = _make_refiner_validate(
        ANNOTATED, bp, proved={}, pinned=specs, goal="all"
    )
    prelude, blocks, order = split_blocks(ANNOTATED)
    dropped = prelude + "".join(blocks[n] for n in order if n != "Demo.succ_pos'")
    assert validate(f"```lean\n{dropped}```") is None

def test_flagged_specs_reports_statement_wrong_on_pinned_node():
    specs = module_decl_specs(PLAIN_MODULE)
    prelude, blocks, order = split_blocks(ANNOTATED)
    blocks["Demo.foo_pos"] = inject_diagnosis(
        blocks["Demo.foo_pos"],
        Diagnosis(status="statement_wrong", reason="false for n = 0"),
        attempts=1,
    )
    annotated = prelude + "".join(blocks[n] for n in order)
    assert _flagged_specs(annotated, specs) == ["Demo.foo_pos"]

    blocks["Demo.foo_pos"] = inject_diagnosis(
        split_blocks(ANNOTATED)[1]["Demo.foo_pos"],
        Diagnosis(status="proof_too_hard", reason="hard"),
        attempts=1,
    )
    annotated = prelude + "".join(blocks[n] for n in order)
    assert _flagged_specs(annotated, specs) == []

def _fenced(module: str) -> Final:
    return Final(author="gen", text=f"```lean\n{module}```")

def test_annotate_generation_rejects_then_accepts(tmp_path):
    module_file = tmp_path / "Demo.lean"
    module_file.write_text(PLAIN_MODULE)
    project = StubProject(module_file, [_good_graph()])
    weakened = ANNOTATED.replace("0 < foo n", "0 ≤ foo n")
    agent = FakeAgent([_fenced(weakened), _fenced(ANNOTATED)])

    bp = asyncio.run(
        _generate_blueprint(
            project,
            statement=PLAIN_MODULE,
            nl_proof=None,
            module_path="Demo.lean",
            make_generator=lambda: agent,
            make_session=Session,
            main_label=None,
            pinned=module_decl_specs(PLAIN_MODULE),
            annotate=True,
        )
    )
    assert bp is not None
    assert "must keep its exact statement" in agent.prompts[1]
    assert "Restructure module" in agent.prompts[0]
    assert "sorry_using [succ_pos']" in module_file.read_text()
