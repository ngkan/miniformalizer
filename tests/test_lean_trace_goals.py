from __future__ import annotations

from dataclasses import dataclass

from miniformalizer.tools.lean_check import _render_invocations

@dataclass
class _Pos:
    line: int
    column: int = 0

@dataclass
class _Sev:
    name: str

@dataclass
class _Msg:
    data: str
    pos: _Pos
    severity: _Sev

@dataclass
class _Inv:
    before: str
    after: str
    tactic: str
    used_constants: list

@dataclass
class _Unit:
    invocations: list
    messages: list

def _unit(invs, msgs=()):
    return _Unit(list(invs), list(msgs))

def test_no_invocations_message():
    out = _render_invocations([_unit([], [])])
    assert "no tactic invocations found" in out

def test_auto_centers_on_no_goals_signature_without_errors():
    invs = [_Inv("⊢ a", "", "rw [h]", []), _Inv("", "", "omega", [])]
    out = _render_invocations([_unit(invs, [])], code="t\nt\n", window=2)
    assert "ran with no goals" in out
    assert "«HERE» omega" in out
    assert "before: (no goals — nothing to act on)" in out

def test_error_token_filter_beats_line_proximity():

    code = "\n".join(
        ["theorem t", "  omega", "  x", "  y", "  rfl", "  z", "  w"]
    )
    invs = [
        _Inv("⊢ g", "", "omega", []),
        _Inv("⊢ g", "", "intro x", []),
        _Inv("", "", "rfl", []),
        _Inv("⊢ h", "⊢ h", "simp", []),
    ]
    msgs = [_Msg("No goals to be solved", _Pos(5), _Sev("ERROR"))]
    out = _render_invocations([_unit(invs, msgs)], code=code, window=1)
    assert "1 error(s) detected" in out
    assert "«HERE» rfl" in out
    assert "«HERE» omega" not in out

def test_multiple_errors_get_separate_windows():
    invs = [_Inv("⊢ g", "⊢ g", f"t{i}", []) for i in range(20)]
    code = "\n".join(["x"] + [f"t{i}" for i in range(20)])
    msgs = [
        _Msg("e1", _Pos(3), _Sev("ERROR")),
        _Msg("e2", _Pos(18), _Sev("ERROR")),
    ]
    out = _render_invocations([_unit(invs, msgs)], code=code, window=1)
    assert "2 error(s) detected" in out
    assert out.count("«HERE»") == 2
    assert "tactic(s) omitted" in out

def test_warnings_are_not_anchors():
    invs = [_Inv("⊢ g", "⊢ g", f"t{i}", []) for i in range(6)]
    msgs = [_Msg("unused", _Pos(2), _Sev("WARNING"))]
    out = _render_invocations([_unit(invs, msgs)], code="t\n" * 8, window=1)

    assert "from the start" in out

def test_focus_overrides_error_detection():
    invs = [_Inv("⊢ g", "", "omega", []), _Inv("⊢ g", "⊢ g", "ring_nf", [])]
    msgs = [_Msg("No goals", _Pos(1), _Sev("ERROR"))]
    out = _render_invocations([_unit(invs, msgs)], code="omega\nring_nf\n", focus="ring_nf")
    assert "focus `ring_nf`" in out
    assert "«HERE» ring_nf" in out
