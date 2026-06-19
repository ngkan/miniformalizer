from __future__ import annotations

from textwrap import dedent

from miniformalizer.autoformalization.harnesses.blueprint_architect.agents import (
    _prover_node_problem,
)

CANON = dedent(
    """\
    @[blueprint (statement := /-- foo holds -/)]
    theorem foo : True := by
      sorry_using []
    """
)

def _code(node: str) -> str:

    return dedent(
        """\
        open Nat

        @[blueprint (statement := /-- parent -/)]
        theorem parent : True := sorry

        """
    ) + node

def test_valid_node_passes():
    node = "@[blueprint (statement := /-- foo holds -/)]\ntheorem foo : True := by trivial\n"
    assert _prover_node_problem(_code(node), "foo", CANON) is None

def test_changed_statement_flagged():
    node = "@[blueprint (statement := /-- foo holds -/)]\ntheorem foo : False := by trivial\n"
    problem = _prover_node_problem(_code(node), "foo", CANON)
    assert problem is not None and "statement" in problem.lower()

def test_cheat_token_flagged():
    node = "@[blueprint (statement := /-- foo holds -/)]\ntheorem foo : True := by native_decide\n"
    problem = _prover_node_problem(_code(node), "foo", CANON)
    assert problem is not None and "native_decide" in problem

def test_axiom_token_flagged_anywhere():

    code = "axiom cheat : True\n\n" + _code(
        "@[blueprint (statement := /-- foo holds -/)]\ntheorem foo : True := by trivial\n"
    )
    assert _prover_node_problem(code, "foo", CANON) is not None

def test_absent_node_is_not_gated():

    code = "open Nat\n\n@[blueprint (statement := /-- parent -/)]\ntheorem parent : True := sorry\n"
    assert _prover_node_problem(code, "foo", CANON) is None

def test_no_node_name_skips_statement_gate_but_keeps_cheat_guard():

    assert _prover_node_problem("theorem foo : True := by trivial\n", None, "") is None
    assert _prover_node_problem("axiom x : True\n", None, "") is not None
