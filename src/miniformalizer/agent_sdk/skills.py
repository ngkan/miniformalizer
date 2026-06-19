from __future__ import annotations

import asyncio
import json
import os
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Sequence

import yaml

from .tool import Tool
from .tool.tool_registry import make_tool

from loguru import logger

@dataclass
class Skill:


    name: str
    description: str
    instructions: str = ""
    license: str | None = None
    compatibility: str | None = None
    metadata: dict[str, str] = field(default_factory=dict)
    _root: Path | None = field(default=None, repr=False)

    @property
    def root(self) -> Path:
        if self._root is None:
            raise RuntimeError(f"Skill {self.name!r} has no root directory set")
        return self._root

    def _safe_path(self, rel: str) -> Path:
        full = (self.root / rel).resolve()
        root = self.root.resolve()
        if not (str(full).startswith(str(root) + os.sep) or full == root):
            raise ValueError(f"Resource path {rel!r} escapes skill root")
        return full

    def list_resources(self) -> list[str]:

        results: list[str] = []
        for subdir in ("references", "scripts"):
            d = self.root / subdir
            if not d.is_dir():
                continue
            for f in sorted(d.rglob("*")):
                if f.is_file():
                    rel = f"{subdir}/{f.relative_to(d).as_posix()}"
                    results.append(rel)
        return results

    def list_scripts(self) -> list[str]:

        d = self.root / "scripts"
        if not d.is_dir():
            return []
        return sorted(
            f.relative_to(d).as_posix()
            for f in d.rglob("*")
            if f.is_file()
        )

    def read_resource(self, rel: str) -> str:

        full = self._safe_path(rel)
        if not full.is_file():
            raise ValueError(f"Resource not found: {rel!r}")
        try:
            return full.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            raise ValueError(f"Resource {rel!r} is binary, not text")

def _parse_frontmatter(path: Path) -> tuple[dict, str]:
    text = path.read_text(encoding="utf-8")
    if not text.startswith("---"):
        raise ValueError(f"{path}: SKILL.md must start with YAML frontmatter '---'")
    parts = text.split("---", 2)
    if len(parts) < 3:
        raise ValueError(f"{path}: SKILL.md has malformed frontmatter")
    fm = yaml.safe_load(parts[1])
    if not isinstance(fm, dict):
        raise ValueError(f"{path}: SKILL.md frontmatter must be a YAML mapping")
    body = parts[2].strip()
    return fm, body

def _validate_skill_name(name: str, dir_name: str) -> list[str]:

    issues: list[str] = []
    if name != dir_name:
        issues.append(f"name {name!r} does not match directory {dir_name!r}")
    if len(name) > 64:
        issues.append(f"name {name!r} exceeds 64 characters")
    if not name.replace("-", "").isalnum():
        issues.append(f"name {name!r} contains characters outside [a-z0-9-]")
    if name.startswith("-") or name.endswith("-") or "--" in name:
        issues.append(f"name {name!r} has invalid hyphen placement")
    if len(name) < 1:
        issues.append("name is empty")
    return issues

def load_skill_from_dir(path: Path) -> Skill:

    md = path / "SKILL.md"
    if not md.is_file():
        raise FileNotFoundError(f"{path}: SKILL.md not found")

    fm, body = _parse_frontmatter(md)

    name = fm.get("name", "")
    desc = fm.get("description", "")
    if not name:
        raise ValueError(f"{path}: SKILL.md missing required 'name' field")
    if not desc:
        raise ValueError(f"{path}: SKILL.md missing required 'description' field")
    if len(desc) > 1024:
        logger.warning("Skill {!r} description is {} chars (spec limit: 1024)", name, len(desc))

    issues = _validate_skill_name(name, path.name)
    for iss in issues:
        logger.warning("Skill {!r}: {}", name, iss)

    meta = fm.get("metadata")
    if meta is None:
        meta = {}
    elif not isinstance(meta, dict):
        logger.warning("Skill {!r}: metadata is not a mapping, ignoring", name)
        meta = {}

    return Skill(
        name=name,
        description=desc,
        instructions=body,
        license=fm.get("license"),
        compatibility=fm.get("compatibility"),
        metadata=meta,
        _root=path.resolve(),
    )

def load_skills_from_dir(path: Path) -> list[Skill]:

    if not path.is_dir():
        logger.warning("Skills directory not found: {}", path)
        return []

    skills: list[Skill] = []
    for child in sorted(path.iterdir()):
        if not child.is_dir():
            continue
        if not (child / "SKILL.md").is_file():
            continue
        try:
            skills.append(load_skill_from_dir(child))
        except (ValueError, yaml.YAMLError) as exc:
            logger.warning("Skipping skill {}: {}", child.name, exc)
    return skills

class SkillToolset:


    def __init__(
        self,
        skills: Sequence[Skill] = (),
        *,
        additional_tools: Sequence[Tool | Callable[..., Any]] = (),
        script_timeout: float = 60.0,
    ) -> None:
        self._skills: dict[str, Skill] = {}
        self._script_timeout = script_timeout
        self._made: list[Tool] | None = None

        for sk in skills:
            if sk.name in self._skills:
                logger.warning("Duplicate skill name {!r} — using last definition", sk.name)
            self._skills[sk.name] = sk

        self._extra: list[Tool] = [
            t if isinstance(t, Tool) else make_tool(t) for t in additional_tools
        ]

    async def list_tools(self) -> list[Tool]:
        if self._made is not None:
            return self._made

        _self = self

        async def list_skills() -> str:

            data = {name: sk.description for name, sk in sorted(_self._skills.items())}
            return json.dumps(data, indent=2)

        async def use_skill(skill_name: str) -> str:

            sk = _self._skills.get(skill_name)
            if sk is None:
                available = ", ".join(sorted(_self._skills))
                return f"Skill {skill_name!r} not found. Available: {available}"
            lines = [
                f"# Skill: {sk.name}",
                f"Description: {sk.description}",
            ]
            if sk.license:
                lines.append(f"License: {sk.license}")
            if sk.compatibility:
                lines.append(f"Compatibility: {sk.compatibility}")
            lines.append("")
            lines.append(sk.instructions)
            lines.append("")
            resources = sk.list_resources()
            if resources:
                lines.append("## Resources")
                for r in sorted(resources):
                    lines.append(f"- {r}")
                lines.append("")
                lines.append(
                    "Use `list_skill_resources` to enumerate, "
                    "`read_skill_resource` to read, "
                    "or `run_skill_script` to execute scripts."
                )
            return "\n".join(lines)

        async def list_skill_resources(skill_name: str) -> str:

            sk = _self._skills.get(skill_name)
            if sk is None:
                available = ", ".join(sorted(_self._skills))
                return f"Skill {skill_name!r} not found. Available: {available}"
            resources = sk.list_resources()
            if not resources:
                return f"Skill {skill_name!r} has no resources."
            return "Resources for " + skill_name + ":\n" + "\n".join(f"  {r}" for r in resources)

        async def read_skill_resource(skill_name: str, resource_path: str) -> str:

            sk = _self._skills.get(skill_name)
            if sk is None:
                available = ", ".join(sorted(_self._skills))
                return f"Skill {skill_name!r} not found. Available: {available}"
            try:
                return sk.read_resource(resource_path)
            except (ValueError, FileNotFoundError, IsADirectoryError) as exc:
                return f"Error reading resource {resource_path!r}: {exc}"

        async def run_skill_script(
            skill_name: str, script_path: str, arguments: str = ""
        ) -> str:

            sk = _self._skills.get(skill_name)
            if sk is None:
                available = ", ".join(sorted(_self._skills))
                return f"Skill {skill_name!r} not found. Available: {available}"

            if not script_path.startswith("scripts" + os.sep):
                script_path = "scripts" + os.sep + script_path

            full = sk._safe_path(script_path)
            if not full.is_file():
                return (
                    f"Script not found: {script_path!r}. "
                    f"Available: {', '.join(sk.list_scripts()) or 'none'}"
                )

            argv = [sys.executable, str(full)]
            if arguments:
                argv.extend(arguments.split())

            try:
                proc = await asyncio.wait_for(
                    asyncio.create_subprocess_exec(
                        *argv,
                        stdout=asyncio.subprocess.PIPE,
                        stderr=asyncio.subprocess.PIPE,
                        cwd=str(sk.root),
                    ),
                    timeout=_self._script_timeout,
                )
                stdout, stderr = await asyncio.wait_for(
                    proc.communicate(), timeout=_self._script_timeout
                )
            except asyncio.TimeoutError:
                return f"Script {script_path!r} timed out after {_self._script_timeout}s"
            except FileNotFoundError:
                return f"Python interpreter not found at {sys.executable!r}"
            except OSError as exc:
                return f"Failed to execute {script_path!r}: {exc}"

            out = stdout.decode("utf-8", errors="replace").strip()
            err = stderr.decode("utf-8", errors="replace").strip()
            parts = []
            if out:
                parts.append(out)
            if err:
                parts.append(f"[stderr]\n{err}")
            if proc.returncode != 0:
                parts.append(f"[exit code {proc.returncode}]")
            return "\n".join(parts) if parts else "(no output)"

        makes = [
            make_tool(list_skills),
            make_tool(use_skill),
            make_tool(list_skill_resources),
            make_tool(read_skill_resource),
            make_tool(run_skill_script),
        ]
        self._made = makes + self._extra
        return self._made

    async def aclose(self) -> None:
        pass
