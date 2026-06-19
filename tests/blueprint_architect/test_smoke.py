from __future__ import annotations

import asyncio
import shutil
from pathlib import Path
from textwrap import dedent

import pytest

from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    node_sorry_free,
    split_blocks,
)

SPIKE = Path("/tmp/la-spike")
_LAKE = shutil.which("lake")

pytestmark = pytest.mark.skipif(
    not _LAKE or not SPIKE.exists() or not (SPIKE / "lakefile.toml").exists(),
    reason="LeanArchitect-example spike not at /tmp/la-spike or lake missing",
)

@pytest.fixture
def smoke_project(tmp_path):

    proj = tmp_path / "Smoke"

    shutil.copytree(SPIKE, proj, symlinks=True)

    return proj

SIMPLE_MODULE = """\
import Architect

@[blueprint (statement := /-- This is trivially true. -/)]
theorem target : True := by
  sorry
"""

@pytest.mark.slow
def test_run_architect_proves_trivial_node(smoke_project):

    module = smoke_project / "Smoke" / "Target.lean"
    module.parent.mkdir(exist_ok=True)
    module.write_text(SIMPLE_MODULE)

    lakefile = smoke_project / "lakefile.toml"
    txt = lakefile.read_text()
    if "Smoke" not in txt:
        lakefile.write_text(
            txt.rstrip()
            + '\n\n[[lean_lib]]\nname = "Smoke"\n'
        )

    import subprocess

    subprocess.run(
        ["lake", "build", "Smoke", ":blueprint"],
        cwd=str(smoke_project),
        capture_output=True,
        text=True,
        timeout=600,
    )

    from miniformalizer.autoformalization.harnesses.blueprint_architect import Blueprint

    bp = Blueprint.from_export(
        smoke_project / ".lake" / "build",
        main_label="target",
    )

    target_nodes = [n for n in bp.nodes if n.label == "target"]
    if not target_nodes:

        target_nodes = [
            n for n in bp.nodes
            if "target" in n.label.lower()
        ]
    assert target_nodes, f"No target node found in {[n.label for n in bp.nodes]}"
    target = target_nodes[0]
    assert not target.is_proven, "target should start unproven"

    from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
        run_architect,
    )

    result = asyncio.run(
        run_architect(
            "",
            project_dir=str(smoke_project),
            module_file=str(module),
            main_label=target.label,
            model="deepseek-v4-flash",
            max_iterations=1,
            node_concurrency=1,
            node_retries=2,
            skip_generation=True,
        )
    )

    final = module.read_text()
    _, blocks, _ = split_blocks(final)
    target_block = next((b for n, b in blocks.items() if "target" in n), "")
    assert target_block, "target block not found after proving"
    assert node_sorry_free(target_block), (
        f"target should be sorry-free after prover run; block:\n{target_block}"
    )
