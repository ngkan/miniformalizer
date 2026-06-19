from __future__ import annotations

import re
import subprocess
import tomllib
from pathlib import Path

_SCRIPTS_DIR = Path(__file__).parent.parent / "scripts"

def is_lean_project(path: Path) -> bool:

    return path.is_dir() and (
        (path / "lakefile.toml").exists() or (path / "lakefile.lean").exists()
    )

def get_project_name(path: Path) -> str:

    lakefile = path / "lakefile.toml"
    if lakefile.exists():
        try:
            data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
            if name := data.get("name"):
                return name
        except Exception:
            pass
    return _to_lean_name(path.name)

def _to_lean_name(raw: str) -> str:
    name = re.sub(r"[^A-Za-z0-9]", "_", raw).strip("_") or "Formalization"
    return name[0].upper() + name[1:]

def init_lean_project(path: Path, name: str | None = None) -> tuple[Path, str]:

    path = path.resolve()
    if name is None:
        name = _to_lean_name(path.name)

    script = _SCRIPTS_DIR / "init_lean_project.sh"
    subprocess.run(["bash", str(script), str(path), name], check=True)

    return path, name
