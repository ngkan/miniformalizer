from __future__ import annotations

import asyncio
import json
import shutil
from pathlib import Path
from textwrap import dedent

import pytest

from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
    Blueprint,
    Diagnosis,
    Node,
    NodeStatus,
    _parse_artifact,
    locate_in_source,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.project import (
    LeanBlueprintProject,
)

FIX = Path(__file__).parent / "fixtures" / "example_export"
ARTIFACTS = FIX / "MyNat.artifacts"

def _bp() -> Blueprint:
    texts = [p.read_text() for p in sorted(ARTIFACTS.glob("*.tex"))]
    return Blueprint.from_artifacts(texts, main_label="thm:flt")

def test_parse_definition_proven():
    node = _parse_artifact((ARTIFACTS / "def:nat-add.tex").read_text())
    assert node is not None
    assert node.label == "def:nat-add"
    assert node.lean_names == ["MyNat.add"]
    assert node.env == "definition"
    assert node.statement_uses == ["MyNat"]
    assert not node.has_proof
    assert node.statement_leanok is True
    assert node.is_proven is True
    assert node.statement_text == "Natural number addition."
    assert node.span is not None
    assert node.span.start_line == 14 and node.span.end_line == 21

def test_parse_theorem_proven():
    node = _parse_artifact((ARTIFACTS / "MyNat.zero_add.tex").read_text())
    assert node is not None and node.has_proof
    assert node.statement_leanok and node.proof_leanok
    assert node.is_proven is True
    assert set(node.statement_uses) == {"def:nat-add", "MyNat"}

def test_parse_theorem_sorry_proof_not_proven():

    node = _parse_artifact((ARTIFACTS / "MyNat.succ_add.tex").read_text())
    assert node is not None and node.has_proof
    assert node.statement_leanok is True
    assert node.proof_leanok is False
    assert node.is_proven is False
    assert node.statement_ready is True

def test_parse_definition_sorry_not_proven():

    node = _parse_artifact((ARTIFACTS / "MyNat.mul.tex").read_text())
    assert node is not None and not node.has_proof
    assert node.statement_leanok is False
    assert node.is_proven is False

def test_parse_informal_notready():
    node = _parse_artifact((ARTIFACTS / "thm:flt.tex").read_text())
    assert node is not None
    assert node.label == "thm:flt"
    assert node.title == "Taylor-Wiles"
    assert node.not_ready is True
    assert node.discussion == 1
    assert node.is_proven is False

    assert node.statement_uses == ["MyNat.mul"]
    assert node.proof_uses == ["MyNat.mul_comm"]
    assert set(node.deps) == {"MyNat.mul", "MyNat.mul_comm"}

def test_graph_loads_all_nodes():
    bp = _bp()
    labels = {n.label for n in bp.nodes}
    assert labels == {
        "MyNat",
        "def:nat-add",
        "MyNat.zero_add",
        "MyNat.succ_add",
        "MyNat.add_comm",
        "MyNat.mul",
        "MyNat.mul_comm",
        "thm:flt",
    }

def test_from_export_reads_lake_artifact_tree(tmp_path):
    build = tmp_path / ".lake" / "build" / "blueprint" / "Example" / "MyNat.artifacts"
    shutil.copytree(ARTIFACTS, build)
    bp = Blueprint.from_export(tmp_path / ".lake" / "build", main_label="thm:flt")
    assert len(bp.nodes) == 8
    assert bp.main() is not None
    assert bp.main().label == "thm:flt"

def test_unproven_reflects_leanok():
    bp = _bp()
    unproven = {n.label for n in bp.unproven()}

    assert unproven == {
        "MyNat.succ_add",
        "MyNat.mul",
        "MyNat.mul_comm",
        "MyNat.add_comm",
    }
    assert not bp.all_proven()

    flt = bp.by_label("thm:flt")
    assert flt is not None
    assert flt.status == NodeStatus.NOT_READY
    assert not flt.is_proven
    assert not flt.is_unproven

def test_topo_order_acyclic():
    bp = _bp()
    order = bp.topo_order()
    assert order is not None
    rank = {label: i for i, label in enumerate(order)}

    assert rank["MyNat"] < rank["def:nat-add"]

def test_topo_order_detects_cycle():
    a = Node(label="A", lean_names=["A"], env="theorem", has_proof=True, proof_uses=["B"])
    b = Node(label="B", lean_names=["B"], env="theorem", has_proof=True, proof_uses=["A"])
    bp = Blueprint(nodes=[a, b])
    assert bp.topo_order() is None
    assert "cycle" in " ".join(bp.validate_structure())

def test_validate_structure_flags_duplicate_labels():
    a1 = Node(label="A", lean_names=["A"], env="theorem")
    a2 = Node(label="A", lean_names=["A2"], env="theorem")
    bp = Blueprint(nodes=[a1, a2], main_label="A")
    assert any("duplicate" in p for p in bp.validate_structure())

def test_reachable_from_main_flags_orphan():
    bp = _bp()
    bp.main_label = "MyNat.add_comm"
    reachable = bp.reachable_from_main()
    assert "MyNat.add_comm" in reachable
    assert "thm:flt" not in reachable
    problems = bp.validate_structure()
    assert any("unreachable" in p for p in problems)

def test_diagnosis_roundtrip():
    d = Diagnosis(
        status="proof_too_hard",
        reason="needs a stronger IH",
        suggested_lemmas=["aux_lemma"],
    )
    assert Diagnosis.from_dict(d.as_dict()) == d

def test_runner_translates_dependency_labels_to_lean_names():
    from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
        _parent_lean_names,
    )

    bp = _bp()
    node = bp.by_label("MyNat.add_comm")
    assert node is not None
    assert _parent_lean_names(bp, node) == [
        "MyNat.add",
        "MyNat",
        "MyNat.zero_add",
        "MyNat.succ_add",
    ]

def test_locate_in_source_from_artifact_span():
    node = _parse_artifact((ARTIFACTS / "MyNat.zero_add.tex").read_text())
    assert node is not None
    text = locate_in_source(node, {node.span.file: (FIX / "MyNat.lean").read_text()})
    assert text is not None
    assert "theorem zero_add" in text
    assert text.startswith("@[simp, blueprint")

def test_split_blocks_roundtrip_and_names():
    from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
        node_sorry_free,
        split_blocks,
    )

    text = (FIX / "MyNat.lean").read_text()
    prelude, blocks, order = split_blocks(text)
    assert order == [
        "MyNat",
        "MyNat.add",
        "MyNat.zero_add",
        "MyNat.succ_add",
        "MyNat.add_comm",
        "MyNat.mul",
        "MyNat.mul_comm",
        "MyNat.flt",
    ]

    assert prelude + "".join(blocks[n] for n in order) == text

    assert node_sorry_free(blocks["MyNat.add"]) is True
    assert node_sorry_free(blocks["MyNat.succ_add"]) is False
    assert node_sorry_free(blocks["MyNat.add_comm"]) is False

def test_split_blocks_splits_off_untagged_trailing_decl():

    from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
        node_shape_problems,
        split_blocks,
    )

    text = dedent(
        """\
        import Architect

        @[blueprint (statement := /-- a helper lemma; note the def of foo -/)]
        lemma helper (n : Nat) : n = n := by
          sorry_using []

        theorem target (n : Nat) : n + 0 = n := by
          simp
        """
    )
    prelude, blocks, order = split_blocks(text)

    assert order == ["helper", "target"]
    assert "target" not in blocks["helper"]
    assert blocks["target"].lstrip().startswith("theorem target")

    assert prelude + "".join(blocks[n] for n in order) == text

    problems = node_shape_problems(text)
    assert any("not tagged" in p and "target" in p for p in problems)

def test_node_shape_rejects_two_decls_in_one_block():

    from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
        node_shape_problems,
    )

    module = dedent(
        """\
        @[blueprint (statement := /-- t -/)]
        theorem t : True := by
          have h : True := trivial
          exact h
        """
    )

    assert node_shape_problems(module) == []

def test_node_sorry_free_counts_admit_and_sorry_using():
    from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
        node_sorry_free,
    )

    assert node_sorry_free("theorem a : True := by trivial")
    assert not node_sorry_free("theorem a : True := by sorry_using [b]")
    assert not node_sorry_free("theorem a : True := by admit")

def test_commit_bodies_rejects_regressing_blocks(tmp_path, monkeypatch):
    from miniformalizer.autoformalization.harnesses.blueprint_architect import verify

    lean = tmp_path / "Test.lean"
    lean.write_text(dedent("""\
        import Architect

        @[blueprint (statement := /-- A. -/)]
        theorem a : True := by
          trivial

        @[blueprint (statement := /-- B. -/)]
        theorem b : True := by
          sorry
    """))

    async def fake_verify(path, *, project_dir=None, timeout=180.0):
        return verify.VerifyResult(ok="bad" not in Path(path).read_text(), diagnostics=[])

    monkeypatch.setattr(verify, "verify_blueprint", fake_verify)
    result = asyncio.run(
        verify.commit_bodies(
            lean,
            {
                "a": dedent("""\
                    @[blueprint (statement := /-- A. -/)]
                    theorem a : True := by
                      bad

                """),
                "b": dedent("""\
                    @[blueprint (statement := /-- B. -/)]
                    theorem b : True := by
                      trivial
                """),
            },
        )
    )
    text = lean.read_text()
    assert result.committed == ["b"]
    assert result.rejected == ["a"]
    assert "theorem a : True := by\n  trivial" in text
    assert "theorem b : True := by\n  trivial" in text

def test_project_prepare_injects_dependency_import_and_content(tmp_path):
    project = tmp_path
    module = project / "Example" / "Target.lean"
    module.parent.mkdir()
    module.write_text("theorem target : True := by trivial\n")
    (project / "lakefile.toml").write_text('name = "Example"\n')
    (project / "lean-toolchain").write_text("leanprover/lean4:v4.29.1\n")
    content = project / "blueprint" / "src" / "content.tex"
    content.parent.mkdir(parents=True)
    content.write_text("\\chapter{Blueprint}\n")

    handle = LeanBlueprintProject.at(project, module)
    assert handle.module_name == "Example.Target"
    assert handle.prepare() is True
    lakefile = (project / "lakefile.toml").read_text()
    assert "LeanArchitect" in lakefile
    assert 'rev = "v4.29.1"' in lakefile
    assert "import Architect" in module.read_text()
    assert "\\inputleanmodule{Example.Target}" in content.read_text()

def test_project_prepare_detects_stale_leanarchitect_manifest(tmp_path):
    project = tmp_path
    module = project / "Example" / "Target.lean"
    module.parent.mkdir()
    module.write_text("import Architect\n\ntheorem target : True := by trivial\n")
    (project / "lakefile.toml").write_text(
        dedent(
            """\
            name = "Example"

            [[require]]
            name = "LeanArchitect"
            scope = "hanwenzhu"
            rev = "v4.29.1"
            """
        )
    )
    (project / "lake-manifest.json").write_text(
        json.dumps(
            {
                "packages": [
                    {
                        "name": "LeanArchitect",
                        "inputRev": "main",
                    }
                ]
            }
        )
    )

    handle = LeanBlueprintProject.at(project, module)

    assert handle.prepare() is True
