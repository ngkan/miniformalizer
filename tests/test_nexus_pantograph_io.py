from __future__ import annotations

from miniformalizer.autoformalization.common.lean_checker.pantograph_io import (
    imports_for_source,
    split_lean_header,
)

def test_import_first_file():
    src = "import A.B\nimport C\n\ntheorem t : True := trivial\n"
    imports, body = split_lean_header(src)
    assert imports == ["A.B", "C"]
    assert "import" not in body
    assert "theorem t" in body

    assert len(src.splitlines()) == len(body.splitlines())

def test_skips_leading_block_comment_before_import():

    src = (
        "/-\nCopyright 2025.\nLicensed under Apache 2.0.\n-/\n"
        "import FormalConjectures.Util.ProblemImports\n\n"
        "theorem t : True := trivial\n"
    )
    imports, body = split_lean_header(src)
    assert imports == ["FormalConjectures.Util.ProblemImports"]
    assert "import FormalConjectures" not in body
    assert len(src.splitlines()) == len(body.splitlines())

def test_single_line_block_comment_and_line_comments():
    src = "/- one liner -/\n-- a note\nimport A\ntheorem t : True := trivial\n"
    imports, body = split_lean_header(src)
    assert imports == ["A"]
    assert "import A" not in body

def test_module_marker_and_qualified_imports():
    src = "module\n\npublic import A.B\nmeta import C\ndef f := 1\n"
    imports, body = split_lean_header(src)
    assert imports == ["A.B", "C"]
    for blanked in ("module", "import A.B", "import C"):
        assert blanked not in body
    assert "def f := 1" in body

def test_no_imports_defaults_to_init():
    assert imports_for_source("theorem t : True := trivial") == ["Init"]
    assert imports_for_source("/- doc -/\nimport A\n") == ["A"]

def test_import_after_real_code_is_left_untouched():
    src = "theorem t : True := trivial\nimport Sneaky\n"
    imports, body = split_lean_header(src)
    assert imports == []
    assert "import Sneaky" in body
