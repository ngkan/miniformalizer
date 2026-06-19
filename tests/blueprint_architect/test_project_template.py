from __future__ import annotations

import json
import tomllib
from pathlib import Path

TEMPLATE = Path(__file__).parents[2] / "templates" / "blueprint_architect_project"

def test_blueprint_project_template_pins_compatible_dependencies() -> None:
    lakefile = tomllib.loads((TEMPLATE / "lakefile.toml").read_text())
    requires = lakefile["require"]

    assert (TEMPLATE / "lean-toolchain").read_text().strip() == (
        "leanprover/lean4:v4.29.1"
    )
    assert [dep["name"] for dep in requires] == ["LeanArchitect", "mathlib"]
    assert requires[0]["rev"] == "v4.29.1"
    assert requires[1]["rev"] == "v4.29.1"

def test_blueprint_project_template_manifest_does_not_use_leanarchitect_main() -> None:
    manifest = json.loads((TEMPLATE / "lake-manifest.json").read_text())
    deps = {
        dep["name"]: dep
        for dep in manifest["packages"]
        if dep["name"] in {"LeanArchitect", "mathlib", "batteries", "Cli"}
    }

    assert deps["LeanArchitect"]["inputRev"] == "v4.29.1"
    assert deps["mathlib"]["inputRev"] == "v4.29.1"
    assert deps["batteries"]["inputRev"] == "v4.29.0"
    assert deps["Cli"]["inputRev"] == "v4.29.0"
