from __future__ import annotations

import asyncio
import json
import shutil
import subprocess
import tomllib
from dataclasses import dataclass
from pathlib import Path

from loguru import logger

from .blueprint import Blueprint

ARCHITECT_REQUIRE_TOML = """
[[require]]
name = "LeanArchitect"
git = "https://github.com/hanwenzhu/LeanArchitect.git"
rev = "{rev}"
"""

def is_lake_project(path: Path) -> bool:
    return (path / "lakefile.toml").exists() or (path / "lakefile.lean").exists()

def has_architect_require(path: Path) -> bool:
    for name in ("lakefile.toml", "lakefile.lean"):
        f = path / name
        if f.exists() and "LeanArchitect" in f.read_text():
            return True
    return False

def _lean_toolchain_tag(path: Path) -> str | None:
    toolchain = path / "lean-toolchain"
    if not toolchain.exists():
        return None
    text = toolchain.read_text().strip()
    marker = "leanprover/lean4:"
    if marker in text:
        return text.split(marker, 1)[1].strip() or None
    return None

def _architect_require_rev(path: Path) -> str | None:
    toml = path / "lakefile.toml"
    if toml.exists():
        try:
            data = tomllib.loads(toml.read_text())
        except tomllib.TOMLDecodeError:
            return None
        requires = data.get("require", [])
        if isinstance(requires, list):
            for dep in requires:
                if isinstance(dep, dict) and dep.get("name") == "LeanArchitect":
                    rev = dep.get("rev") or dep.get("inputRev")
                    return str(rev) if rev is not None else None
        return None

    lakefile_lean = path / "lakefile.lean"
    if not lakefile_lean.exists():
        return None
    text = lakefile_lean.read_text()
    if "LeanArchitect" not in text:
        return None

    after = text.split("LeanArchitect", 1)[1]
    if "@" not in after:
        return None
    quoted = after.split("@", 1)[1].split('"')
    return quoted[1] if len(quoted) > 1 else None

def _manifest_architect_input_rev(path: Path) -> str | None:
    manifest = path / "lake-manifest.json"
    if not manifest.exists():
        return None
    try:
        data = json.loads(manifest.read_text())
    except json.JSONDecodeError:
        return None
    for dep in data.get("packages", []):
        if isinstance(dep, dict) and dep.get("name") == "LeanArchitect":
            rev = dep.get("inputRev")
            return str(rev) if rev is not None else None
    return None

def _architect_manifest_is_stale(path: Path) -> bool:
    desired = _architect_require_rev(path)
    if not desired:
        return False
    recorded = _manifest_architect_input_rev(path)
    return recorded != desired

def ensure_architect_require(path: Path) -> bool:

    if has_architect_require(path):
        return False
    toml = path / "lakefile.toml"
    if toml.exists():
        rev = _lean_toolchain_tag(path) or "main"
        require = ARCHITECT_REQUIRE_TOML.format(rev=rev)
        toml.write_text(toml.read_text().rstrip() + "\n" + require)
        logger.info("Injected LeanArchitect require into {}", toml)
        return True
    logger.warning(
        "lakefile.lean present but LeanArchitect require missing — add it manually:\n{}",
        ARCHITECT_REQUIRE_TOML,
    )
    return False

def module_name_from_file(project_dir: Path, lean_file: Path) -> str:

    rel = lean_file.resolve().relative_to(project_dir.resolve())
    if rel.suffix != ".lean":
        raise ValueError(f"{lean_file} is not a .lean file")
    return ".".join(rel.with_suffix("").parts)

def ensure_architect_import(lean_file: Path) -> bool:

    if not lean_file.exists():
        logger.warning("target Lean module does not exist yet: {}", lean_file)
        return False
    text = lean_file.read_text()
    if "import Architect" in text:
        return False
    lines = text.splitlines()
    insert_at = 0
    if lines and lines[0].strip() == "module":
        insert_at = 1
        if len(lines) > 1 and lines[1].strip() == "":
            insert_at = 2
    while insert_at < len(lines) and lines[insert_at].startswith("import "):
        insert_at += 1
    lines.insert(insert_at, "import Architect")
    lean_file.write_text("\n".join(lines) + ("\n" if text.endswith("\n") else ""))
    logger.info("Inserted `import Architect` into {}", lean_file)
    return True

def ensure_content_wiring(project_dir: Path, module_name: str) -> bool:

    content = project_dir / "blueprint" / "src" / "content.tex"
    if not content.exists():
        logger.warning(
            "No leanblueprint content file at {}; run `leanblueprint new` if "
            "you want a rendered blueprint document.",
            content,
        )
        return False
    text = content.read_text()
    marker = f"\\inputleanmodule{{{module_name}}}"
    if marker in text:
        return False
    suffix = "" if text.endswith("\n") else "\n"
    content.write_text(
        text
        + suffix
        + "% LeanArchitect export for the target formalization.\n"
        + marker
        + "\n"
    )
    logger.info("Added {} to {}", marker, content)
    return True

@dataclass
class BuildOutcome:
    ok: bool
    log: str

@dataclass
class LeanBlueprintProject:


    project_dir: Path
    main_module_file: Path
    lean_toolchain_timeout: float = 1200.0

    @property
    def build_dir(self) -> Path:
        return self.project_dir / ".lake" / "build"

    @property
    def module_name(self) -> str:
        return module_name_from_file(self.project_dir, self.main_module_file)

    @classmethod
    def at(
        cls, project_dir: str | Path, main_module_file: str | Path
    ) -> "LeanBlueprintProject":
        proj = Path(project_dir).resolve()
        if not is_lake_project(proj):
            raise FileNotFoundError(
                f"{proj} is not a Lake project (no lakefile.toml/lean). "
                "Run `leanblueprint new` first."
            )
        return cls(project_dir=proj, main_module_file=Path(main_module_file).resolve())

    async def _run(self, *args: str, timeout: float | None = None) -> BuildOutcome:
        try:
            proc = await asyncio.to_thread(
                subprocess.run,
                list(args),
                cwd=str(self.project_dir),
                capture_output=True,
                text=True,
                timeout=timeout or self.lean_toolchain_timeout,
            )
        except subprocess.TimeoutExpired:
            return BuildOutcome(ok=False, log=f"timeout running {' '.join(args)}")
        except FileNotFoundError:
            return BuildOutcome(ok=False, log=f"command not found: {args[0]}")
        log = (proc.stdout + proc.stderr).strip()
        return BuildOutcome(ok=proc.returncode == 0, log=log)

    async def lake_update(self) -> BuildOutcome:
        return await self._run("lake", "update", "LeanArchitect")

    async def build_blueprint_export(self) -> BuildOutcome:

        module = self.module_name
        rel = Path(*module.split("."))
        mod_out = self.build_dir / "blueprint" / "module"
        art_dir = mod_out / f"{rel}.artifacts"
        if art_dir.exists():
            await asyncio.to_thread(shutil.rmtree, art_dir, ignore_errors=True)

        for suffix in (".tex", ".tex.hash", ".tex.trace"):
            (mod_out / f"{rel}{suffix}").unlink(missing_ok=True)
        return await self._run("lake", "build", f"{module}:blueprint")

    async def graph(self, *, main_label: str | None = None) -> tuple[Blueprint, BuildOutcome]:

        outcome = await self.build_blueprint_export()
        if not outcome.ok:
            logger.warning("`lake build :blueprint` failed:\n{}", outcome.log[:2000])
            return Blueprint(nodes=[], main_label=main_label), outcome
        bp = Blueprint.from_export(self.build_dir, main_label=main_label)
        if not bp.nodes:

            arts = sorted((self.build_dir / "blueprint").glob("**/*.artifacts/*.tex"))
            logger.warning(
                "`lake build :blueprint` succeeded but yielded 0 nodes after a "
                "clean build: {} artifact tex file(s) under {}/blueprint{}",
                len(arts),
                self.build_dir,
                "" if not arts else " — they exist but parsed to nothing; check "
                "the artifact format: " + ", ".join(a.name for a in arts[:8]),
            )
        return bp, outcome

    def prepare(self) -> bool:

        dep_changed = ensure_architect_require(self.project_dir)
        if not dep_changed and _architect_manifest_is_stale(self.project_dir):
            logger.info(
                "LeanArchitect manifest entry is stale; will run "
                "`lake update LeanArchitect`"
            )
            dep_changed = True
        try:
            module_name = self.module_name
        except ValueError as exc:
            logger.warning("Cannot infer module name for content wiring: {}", exc)
            module_name = ""
        ensure_architect_import(self.main_module_file)
        if module_name:
            ensure_content_wiring(self.project_dir, module_name)
        return dep_changed
