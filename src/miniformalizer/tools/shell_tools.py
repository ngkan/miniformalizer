from __future__ import annotations

import subprocess
from pathlib import Path

from ..agent_sdk.tool import ToolList

_MAX_OUTPUT = 10_000

_SAFE_PREFIXES = (
    "lake ",
    "git ",
    "lean ",
    "grep ",
    "rg ",
    "find ",
    "ls ",
    "cat ",
    "head ",
    "tail ",
    "echo ",
    "pwd",
    "wc ",
    "diff ",
    "test ",
    "true",
    "false",
)

_BLOCKED_PATTERNS = (
    "rm ",
    "rmdir",
    "mv ",
    "cp ",
    "chmod",
    "chown",
    "dd ",
    "mkfs",
    "sudo",
    "su ",
    "> /",
    ">> /",
    "curl",
    "wget",
    "pip ",
    "pip3",
    "npm ",
    "yarn",
    "|sh",
    "| sh",
    "|bash",
    "| bash",
    "eval ",
    "exec ",
    "python -c",
    "python3 -c",
)

_EDIT_BLOCKED_PATTERNS = (
    "sed -i",
    "sed --in-place",
    "awk ",
    "tee ",
    "> ",
    ">> ",
    "patch ",
    "truncate ",
    "nano ",
    "vim ",
    "vi ",
    "emacs ",
    "ed ",
    "sponge ",
)

def _is_safe(command: str, extra_patterns: tuple[str, ...] = ()) -> tuple[bool, str]:
    stripped = command.strip()
    for pat in _BLOCKED_PATTERNS + extra_patterns:
        if pat in stripped:
            return False, f"Command contains blocked pattern: {pat!r}"
    return True, ""

def _run(command: str, run_cwd: str | None) -> str:
    try:
        result = subprocess.run(
            command,
            shell=True,
            capture_output=True,
            text=True,
            cwd=run_cwd,
            timeout=120,
        )
    except subprocess.TimeoutExpired:
        return "Error: command timed out after 120 seconds"
    except OSError as e:
        return f"Error: {e}"

    combined = result.stdout
    if result.stderr:
        combined = combined + result.stderr if combined else result.stderr
    if len(combined) > _MAX_OUTPUT:
        combined = combined[:_MAX_OUTPUT] + f"\n...[truncated, {len(combined)} total chars]"
    return combined if combined.strip() else f"(exit {result.returncode})"

def bash(command: str, cwd: str = "") -> str:

    ok, reason = _is_safe(command)
    if not ok:
        return f"Error: {reason}"
    return _run(command, str(Path(cwd).resolve()) if cwd else None)

def read_only_bash(command: str, cwd: str = "") -> str:

    ok, reason = _is_safe(command, _EDIT_BLOCKED_PATTERNS)
    if not ok:
        return f"Error: {reason}"
    return _run(command, str(Path(cwd).resolve()) if cwd else None)

def scoped_bash(repo_root: str | Path | None = None, *, write: bool = True) -> ToolList:

    root = Path(repo_root).resolve() if repo_root is not None else Path.cwd()
    extra = _EDIT_BLOCKED_PATTERNS if not write else ()

    def bash(command: str, cwd: str = "") -> str:

        if cwd and Path(cwd).is_absolute():
            return "Error: absolute cwd paths are not allowed; use a path relative to the repository root"
        ok, reason = _is_safe(command, extra)
        if not ok:
            return f"Error: {reason}"
        return _run(command, str(root / cwd) if cwd else str(root))

    return [bash]

def shell_tools(*, write: bool = True) -> ToolList:

    return [bash if write else read_only_bash]
