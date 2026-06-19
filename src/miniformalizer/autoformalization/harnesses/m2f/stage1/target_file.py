from __future__ import annotations

import tomllib
from pathlib import Path

from .....schema.dataset_record import DatasetRecord

def _library_root(project_dir: Path) -> str:

    lakefile = project_dir / "lakefile.toml"
    if lakefile.exists():
        with lakefile.open("rb") as f:
            data = tomllib.load(f)
        libs = data.get("lean_lib", [])
        if libs:
            return libs[0]["name"]
        name = data.get("name")
        if name:
            return name
    return project_dir.name

def target_file(item: DatasetRecord, project_dir: Path) -> Path:

    ctx = item.context
    parts: list[str] = [_library_root(project_dir)]

    if ctx.chapter_number is not None:
        parts.append(f"Chap{ctx.chapter_number:02d}")
        if ctx.section_number is not None:
            parts.append(f"section{str(ctx.section_number).zfill(2)}")
    elif ctx.section_number is not None:
        parts.append(f"section{str(ctx.section_number).zfill(2)}")
    else:
        parts.append("Main")

    rel = Path(*parts).with_suffix(".lean")
    full = project_dir / rel
    full.parent.mkdir(parents=True, exist_ok=True)
    return full
