from __future__ import annotations

import asyncio
import shutil
from pathlib import Path
from textwrap import dedent

import pytest

from miniformalizer.autoformalization.harnesses.blueprint_architect import Blueprint
from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    CommitResult,
    commit_bodies,
    split_blocks,
    verify_blueprint,
)

SPIKE = Path("/tmp/la-spike")
MYNAT = SPIKE / "Example" / "MyNat.lean"
_LAKE = shutil.which("lake")
HAS_LAKE = _LAKE is not None

pytestmark = pytest.mark.skipif(
    not HAS_LAKE or not SPIKE.exists() or not MYNAT.exists(),
    reason="LeanArchitect-example spike not at /tmp/la-spike or lake missing",
)

MINIMAL_SRC = """\
import Architect

@[blueprint (statement := /-- Trivial statement. -/)]
theorem a : True := by
  trivial

@[blueprint (statement := /-- Another trivial statement. -/)]
theorem b : True := by
  sorry
"""

def test_from_export_matches_real_build():
    bp = Blueprint.from_export(SPIKE / ".lake" / "build", main_label="thm:flt")
    assert len(bp.nodes) == 8
    assert bp.main().label == "thm:flt"
    assert len(bp.unproven()) == 4

    reachable = bp.reachable_from_main()
    assert "MyNat.mul" in reachable
    assert "def:nat-add" in reachable
    assert "MyNat" in reachable
    unreachable = {"MyNat.add_comm", "MyNat.succ_add", "MyNat.zero_add"}
    assert {n.label for n in bp.nodes if n.label not in reachable} == unreachable

def test_verify_file_on_real_module():
    res = asyncio.run(
        verify_blueprint(MYNAT, project_dir=SPIKE, timeout=120)
    )

    assert res.ok
    assert res.n_errors == 0

@pytest.fixture
def minimal_file(tmp_path):

    f = tmp_path / "Minimal.lean"
    f.write_text(MINIMAL_SRC)
    return f

def test_commit_bodies_accepts_sound_replacement(minimal_file):

    bad_block = """\
@[blueprint (statement := /-- Another trivial statement. -/)]
theorem b : True := by
  trivial
"""
    result: CommitResult = asyncio.run(
        commit_bodies(
            minimal_file,
            {"b": bad_block},
            project_dir=SPIKE,
        )
    )
    assert result.committed == ["b"]
    assert not result.rejected
    assert result.final_ok

def test_commit_bodies_rejects_type_error(minimal_file):

    bad_block = """\
@[blueprint (statement := /-- Another trivial statement. -/)]
theorem b : True := by
  exact (1 : Nat)  -- type error: True is Prop, 1 is Nat
"""
    result: CommitResult = asyncio.run(
        commit_bodies(
            minimal_file,
            {"b": bad_block},
            project_dir=SPIKE,
        )
    )
    assert "b" in result.rejected
    assert result.final_ok

def test_commit_bodies_keeps_good_reverts_bad(minimal_file):

    bad = """\
@[blueprint (statement := /-- Trivial statement. -/)]
theorem a : True := by
  exact (True.intro  -- syntax error
"""
    good = """\
@[blueprint (statement := /-- Another trivial statement. -/)]
theorem b : True := by
  trivial
"""
    a_block = split_blocks(minimal_file.read_text())[1]["a"]
    result: CommitResult = asyncio.run(
        commit_bodies(
            minimal_file,
            {"a": bad, "b": good},
            project_dir=SPIKE,
        )
    )

    assert "b" in result.committed
    assert "a" in result.rejected
    assert result.final_ok
    final_text = minimal_file.read_text()
    assert a_block in final_text

def test_runner_cold_boot_parses_graph():

    from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
        run_architect,
    )

    result = asyncio.run(
        run_architect(
            "",
            project_dir=str(SPIKE),
            module_file=str(MYNAT),
            main_label="thm:flt",
            max_iterations=0,
            skip_generation=True,
        )
    )
    assert not result.solved
    assert result.iterations == 0
    assert result.blueprint is not None
    assert len(result.blueprint.nodes) == 8
