from __future__ import annotations

from miniformalizer.autoformalization.common.lean_integrity import (
    check_lean_integrity,
    declaration_headers,
)

def test_declaration_headers_are_namespace_aware() -> None:
    text = """\
namespace Foo

theorem bar (n : Nat) : n = n := by
  sorry

end Foo
"""

    assert declaration_headers(text) == {"Foo.bar": "theorembar(n:Nat):n=n"}

def test_integrity_allows_proof_body_changes() -> None:
    before = "theorem target : True := by\n  sorry\n"
    after = "theorem target : True := by\n  trivial\n"

    assert check_lean_integrity(before, after).ok is True

def test_integrity_ignores_operator_whitespace() -> None:

    before = "theorem target : a - 2 * b k = c := by\n  sorry\n"
    after = "theorem target : a -2 * b k = c := by\n  ring\n"

    assert check_lean_integrity(before, after).ok is True

def test_integrity_rejects_changed_original_statement() -> None:
    before = "theorem target : False := by\n  sorry\n"
    after = "theorem target : True := by\n  trivial\n"

    report = check_lean_integrity(before, after)

    assert report.ok is False
    assert report.error == "Lean integrity failed: changed declaration header target"

def test_integrity_rejects_new_forbidden_tokens() -> None:
    before = "theorem target : True := by\n  sorry\n"
    after = """\
axiom fake : False

theorem target : True := by
  native_decide
"""

    report = check_lean_integrity(before, after)

    assert report.ok is False
    assert "introduced forbidden token axiom" in report.error
    assert "introduced forbidden token native_decide" in report.error
