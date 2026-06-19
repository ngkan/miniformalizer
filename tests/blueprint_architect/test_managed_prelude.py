from __future__ import annotations

from textwrap import dedent

from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    LEAN_OPTIONS,
    extract_header,
    normalize_prelude,
    prelude_import_problems,
    prelude_set_option_problems,
    strip_managed_prelude,
)

_OPTS = "set_option maxHeartbeats 400000"

def test_extract_header_captures_module_and_imports():
    src = dedent(
        """\
        module

        import Mathlib
        import Architect

        open Nat

        @[blueprint (statement := /-- d -/)]
        def d : Nat := 0
        """
    )
    header = extract_header(src)
    assert header.splitlines() == ["module", "", "import Mathlib", "import Architect"]

    assert "open Nat" not in header

def test_extract_header_keeps_leading_comment_block():
    src = "-- license\nimport Mathlib\n\ndef d : Nat := 0\n"
    assert extract_header(src) == "-- license\nimport Mathlib"

def test_normalize_prelude_injects_frozen_header_and_strips_agent_imports():
    header = "import Mathlib\nimport Architect"
    agent = dedent(
        """\
        import Mathlib.Wrong
        import Architect
        set_option maxHeartbeats 1

        open Nat

        @[blueprint (statement := /-- d -/)]
        def d : Nat := 0
        """
    )
    out = normalize_prelude(agent, _OPTS, header=header)

    assert "import Mathlib.Wrong" not in out
    assert "set_option maxHeartbeats 1" not in out
    assert out.startswith("import Mathlib\nimport Architect\n")
    assert _OPTS in out

    assert "open Nat" in out and "def d : Nat := 0" in out

def test_normalize_prelude_idempotent_with_header():
    header = "import Mathlib"
    agent = "import Mathlib\n\ndef d : Nat := 0\n"
    once = normalize_prelude(agent, _OPTS, header=header)
    twice = normalize_prelude(once, _OPTS, header=header)
    assert once == twice

def test_extract_header_skips_marker_on_restamped_file():

    header = "import Mathlib\nimport Architect"
    body = "def d : Nat := 0\n"
    stamped = normalize_prelude("import Mathlib\nimport Architect\n\n" + body,
                                _OPTS, header=header)
    assert "BLUEPRINT OPTIONS" in stamped
    assert extract_header(stamped) == header

def test_normalize_prelude_restamp_is_idempotent():

    header = "import Mathlib"
    once = normalize_prelude("import Mathlib\n\ndef d : Nat := 0\n", _OPTS, header=header)
    twice = normalize_prelude(once, _OPTS, header=header)
    assert once == twice
    assert once.count("BLUEPRINT OPTIONS BEGIN") == 1
    assert once.count("BLUEPRINT OPTIONS END") == 1

def test_normalize_prelude_strips_legacy_marker_region():

    legacy = (
        "import Mathlib\n\n"
        "-- BLUEPRINT OPTIONS BEGIN (managed by the harness — do not edit)\n"
        "set_option maxHeartbeats 1\n"
        "-- BLUEPRINT OPTIONS END\n\n"
        "def d : Nat := 0\n"
    )
    out = normalize_prelude(legacy, _OPTS, header="import Mathlib")
    assert "do not edit)" not in out
    assert out.count("BLUEPRINT OPTIONS BEGIN") == 1
    assert "set_option maxHeartbeats 1" not in out and _OPTS in out

def test_normalize_prelude_without_header_keeps_agent_imports():

    agent = "import Foo\n\ndef d : Nat := 0\n"
    out = normalize_prelude(agent, _OPTS)
    assert "import Foo" in out

def test_prelude_import_problems_flags_extra_import():
    header = "import Mathlib\nimport Architect"
    module = "import Mathlib\nimport Architect\nimport Sneaky\n\ndef d : Nat := 0\n"
    problems = prelude_import_problems(module, header)
    assert any("import Sneaky" in p for p in problems)

def test_prelude_import_problems_allows_echoed_header():
    header = "import Mathlib\nimport Architect"
    module = "import Mathlib\nimport Architect\n\ndef d : Nat := 0\n"
    assert prelude_import_problems(module, header) == []

def test_prelude_import_problems_ignores_open_and_namespace():
    header = "import Mathlib"
    module = "import Mathlib\n\nopen Nat\nnamespace Foo\n\ndef d : Nat := 0\n"
    assert prelude_import_problems(module, header) == []

def test_strip_managed_prelude_keeps_opens_and_nodes():

    stamped = normalize_prelude(
        "import Mathlib\nimport Architect\n\nopen Nat\n\n"
        "@[blueprint (statement := /-- d -/)]\ndef d : Nat := 0\n",
        _OPTS,
        header="import Mathlib\nimport Architect",
    )
    body = strip_managed_prelude(stamped)
    assert "import" not in body
    assert "set_option" not in body
    assert "BLUEPRINT OPTIONS" not in body
    assert body.startswith("open Nat")
    assert "@[blueprint (statement := /-- d -/)]" in body and "def d : Nat := 0" in body

def test_set_option_guard_still_independent():

    module = "import Mathlib\nset_option foo true\n\ndef d : Nat := 0\n"
    assert prelude_set_option_problems(module, LEAN_OPTIONS)
