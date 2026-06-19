from __future__ import annotations

import os
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

import yaml

LEAN_PROJECT_TEMPLATE = "https://github.com/leanprover-community/LeanProject"

DEFAULT_PROJECT = {
    "name": "lean-project",
    "lean_root": ".",
    "source_doc": None,
    "mcp": {"lean-lsp": "uvx lean-lsp-mcp"},
    "skills_dir": ".agents/skills",
    "agent": "prover",
    "agents": {},
}

@dataclass
class Project:


    root: Path
    name: str
    lean_root: Path
    source_doc: Optional[Path]
    skills_dir: Path
    mcp: dict[str, str]
    agent: str
    agents: dict[str, dict]

    @property
    def state_path(self) -> Path:
        return self.root / ".miniformalizer" / "state.json"

    @property
    def config_path(self) -> Path:
        return self.root / ".miniformalizer" / "project.yaml"

    def init_here(self) -> None:

        cfg_dir = Path.cwd() / ".miniformalizer"
        cfg_dir.mkdir(exist_ok=True)
        cfg_path = cfg_dir / "project.yaml"
        if cfg_path.exists():
            print(f"already initialized: {cfg_path}")
            return
        cfg_path.write_text(yaml.safe_dump({"name": Path.cwd().name}, sort_keys=False))
        print(f"initialized {cfg_path}")
        print("edit it to point at your Lean project and source doc, then run `miniformalizer prove <theorem>`")

    def agent_config(self, name: str) -> dict:

        return dict(self.agents.get(name, {}))

def new_lean_project(parent: Path, name: str) -> None:

    dest = parent / name
    if dest.exists():
        print(f"directory already exists: {dest}")
        return
    print(f"cloning {LEAN_PROJECT_TEMPLATE} into {dest} ...")
    subprocess.run(
        ["git", "clone", LEAN_PROJECT_TEMPLATE, str(dest)],
        check=True,
    )

    subprocess.run(["git", "remote", "remove", "origin"], cwd=dest, check=False)
    cfg_dir = dest / ".miniformalizer"
    cfg_dir.mkdir(exist_ok=True)
    cfg_path = cfg_dir / "project.yaml"
    cfg_path.write_text(yaml.safe_dump({"name": name}, sort_keys=False))
    print(f"created {dest}")
    print(f"initialized {cfg_path}")
    print(f"cd {name} && lake build   # then: miniformalizer prove <theorem>")

def _find_project_root(start: Path) -> Optional[Path]:

    cur = start.resolve()
    while True:
        if (cur / ".miniformalizer" / "project.yaml").exists():
            return cur
        if cur.parent == cur:
            return None
        cur = cur.parent

def load_project(start_dir: Path) -> Project:

    root = _find_project_root(start_dir)
    if root is None:
        root = start_dir.resolve()
        data = dict(DEFAULT_PROJECT)
        data["name"] = root.name
    else:
        with open(root / ".miniformalizer" / "project.yaml") as f:
            data = yaml.safe_load(f) or {}
        for k, v in DEFAULT_PROJECT.items():
            data.setdefault(k, v)

    lean_root = (root / data["lean_root"]).resolve()
    source_doc = Path(data["source_doc"]).resolve() if data.get("source_doc") else None
    skills_dir = (lean_root / data["skills_dir"]).resolve()

    return Project(
        root=root,
        name=data["name"],
        lean_root=lean_root,
        source_doc=source_doc,
        skills_dir=skills_dir,
        mcp=data.get("mcp", {}),
        agent=data.get("agent", "prover"),
        agents=data.get("agents", {}) or {},
    )

def preflight(project: Project) -> None:

    import sys

    if not project.lean_root.is_dir():
        raise RuntimeError(f"lean_root does not exist: {project.lean_root}")

    if shutil.which("lean") is None:
        print(
            "warning: `lean` not found on PATH; Lean checks will fail inside agents",
            file=sys.stderr,
        )

    if shutil.which("lake") is None:
        print(
            "warning: `lake` not found on PATH; Lean builds will fail inside agents",
            file=sys.stderr,
        )

    state_dir = project.root / ".miniformalizer"
    state_dir.mkdir(exist_ok=True)
    if not os.access(state_dir, os.W_OK):
        raise RuntimeError(f"cannot write to {state_dir}")
