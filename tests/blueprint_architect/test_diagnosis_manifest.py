from __future__ import annotations

from textwrap import dedent

from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
    Diagnosis,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
    _parse_diagnosis_header,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    inject_diagnosis,
    parse_block_diagnosis,
    split_blocks,
    strip_diagnosis,
)

BLOCK = dedent(
    """\
    @[blueprint
      (statement := /-- zero is a left identity -/)
      (proof := /-- by induction, citing `MyNat.add_succ` -/)]
    theorem MyNat.zero_add (n : MyNat) : 0 + n = n := by
      sorry_using [MyNat.add_succ]
    """
)

DIAG = Diagnosis(
    status="proof_too_hard",
    reason="needs a successor lemma",
    suggested_lemmas=["MyNat.succ_add"],
)

def test_inject_parse_round_trip():
    out = inject_diagnosis(BLOCK, DIAG, attempts=2)
    got, attempts = parse_block_diagnosis(out)
    assert got is not None
    assert got.status == "proof_too_hard"
    assert got.reason == "needs a successor lemma"
    assert got.suggested_lemmas == ["MyNat.succ_add"]
    assert attempts == 2

def test_inject_places_comments_after_attribute():
    out = inject_diagnosis(BLOCK, DIAG, attempts=1)
    lines = out.splitlines()
    diag_at = next(i for i, ln in enumerate(lines) if ln.startswith("-- DIAGNOSIS"))
    attr_close = next(i for i, ln in enumerate(lines) if ln.rstrip().endswith(")]"))
    decl_at = next(i for i, ln in enumerate(lines) if ln.startswith("theorem"))
    assert attr_close < diag_at < decl_at

def test_inject_replaces_previous_diagnosis():
    once = inject_diagnosis(BLOCK, DIAG, attempts=1)
    newer = Diagnosis(status="statement_wrong", reason="false for n = 0")
    twice = inject_diagnosis(once, newer, attempts=3)
    assert twice.count("-- DIAGNOSIS:") == 1
    got, attempts = parse_block_diagnosis(twice)
    assert got is not None and got.status == "statement_wrong"
    assert attempts == 3

def test_comments_stay_in_their_block_through_split():
    module = (
        "import Architect\n\n"
        + inject_diagnosis(BLOCK, DIAG, attempts=1)
        + "\n@[blueprint (statement := /-- t -/)]\ntheorem clean : True := by trivial\n"
    )
    _, blocks, order = split_blocks(module)
    assert order == ["MyNat.zero_add", "clean"]
    assert "-- DIAGNOSIS" in blocks["MyNat.zero_add"]
    assert "-- DIAGNOSIS" not in blocks["clean"]

def test_strip_is_idempotent_and_restores_block():
    out = inject_diagnosis(BLOCK, DIAG, attempts=1)
    stripped = strip_diagnosis(out)
    assert "DIAGNOSIS" not in stripped
    assert strip_diagnosis(stripped) == stripped
    assert "theorem MyNat.zero_add" in stripped
    assert "sorry_using [MyNat.add_succ]" in stripped

def test_parse_accepts_legacy_lemmas_key():
    block = dedent(
        """\
        @[blueprint (statement := /-- t -/)]
        -- DIAGNOSIS: proof_too_hard
        -- LEMMAS: Foo.bar, Foo.baz
        theorem t : True := by sorry
        """
    )
    got, _ = parse_block_diagnosis(block)
    assert got is not None
    assert got.suggested_lemmas == ["Foo.bar", "Foo.baz"]

def test_parse_no_diagnosis_returns_none():
    got, attempts = parse_block_diagnosis(BLOCK)
    assert got is None and attempts == 0

def test_prover_header_accepts_dependencies_key():
    block = dedent(
        """\
        -- DIAGNOSIS: proof_too_hard
        -- REASON: too hard
        -- DEPENDENCIES: Foo.mono
        @[blueprint] theorem t : True := by sorry"""
    )
    diag, rest = _parse_diagnosis_header(block)
    assert diag is not None
    assert diag.suggested_lemmas == ["Foo.mono"]
    assert rest.startswith("@[blueprint]")

def test_header_parser_ignores_inline_history():

    block = inject_diagnosis(BLOCK, DIAG, attempts=1)
    diag, rest = _parse_diagnosis_header(block)
    assert diag is None
    assert rest == block
