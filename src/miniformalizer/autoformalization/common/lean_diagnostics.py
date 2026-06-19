from __future__ import annotations

import asyncio
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

@dataclass(frozen=True, order=True)
class Range:


    start_line: int
    start_col: int
    end_line: int
    end_col: int

    def intersects(self, other: Range) -> bool:
        return not (
            self.end_line < other.start_line
            or (self.end_line == other.start_line and self.end_col <= other.start_col)
            or other.end_line < self.start_line
            or (other.end_line == self.start_line and other.end_col <= self.start_col)
        )

    def union(self, other: Range) -> Range:

        if self <= other:
            sl, sc = self.start_line, self.start_col
        else:
            sl, sc = other.start_line, other.start_col
        if self.end_line > other.end_line or (
            self.end_line == other.end_line and self.end_col > other.end_col
        ):
            el, ec = self.end_line, self.end_col
        else:
            el, ec = other.end_line, other.end_col
        return Range(sl, sc, el, ec)

    @classmethod
    def from_line(cls, line: int) -> Range:
        return cls(line, 0, line + 1, 0)

    @classmethod
    def from_line_range(cls, start: int, end: int) -> Range:
        return cls(start, 0, end, 0)

@dataclass(frozen=True)
class Diagnostic:


    range: Range
    severity: Literal["error", "warning", "info"]
    message: str

_LEAN_DIAG_RE = re.compile(
    r"^(.+?):(\d+):(\d+):\s*(error|warning|info)\s*:\s*(.+)",
    re.MULTILINE,
)

def _parse_lean_output(raw: str) -> list[Diagnostic]:

    diags: list[Diagnostic] = []
    for m in _LEAN_DIAG_RE.finditer(raw):
        path, line_s, col_s, severity, msg = m.groups()
        line = int(line_s) - 1
        col = int(col_s)
        diags.append(
            Diagnostic(
                range=Range(line, col, line, col + 1),
                severity=severity,
                message=msg.strip(),
            )
        )
    return diags

async def verify_file(
    file_path: str | Path,
    *,
    project_dir: str | Path | None = None,
    timeout: float = 120.0,
) -> tuple[bool, list[Diagnostic]]:

    file_path = str(file_path)
    cwd = str(project_dir) if project_dir is not None else None

    try:
        proc = await asyncio.to_thread(
            subprocess.run,
            ["lake", "env", "lean", file_path],
            capture_output=True,
            text=True,
            timeout=timeout,
            cwd=cwd,
        )
        raw = (proc.stdout + proc.stderr).strip()
    except subprocess.TimeoutExpired:
        return False, [
            Diagnostic(
                range=Range(0, 0, 0, 1),
                severity="error",
                message=f"Timeout: lean check took > {timeout}s",
            )
        ]
    except FileNotFoundError:
        return False, [
            Diagnostic(
                range=Range(0, 0, 0, 1),
                severity="error",
                message="Error: `lake` not found on PATH",
            )
        ]

    if not raw or raw == "No diagnostics — file is clean.":
        return True, []

    diags = _parse_lean_output(raw)
    if not diags:

        diags = [
            Diagnostic(
                range=Range(0, 0, 0, 1),
                severity="error",
                message=raw[:500],
            )
        ]

    ok = not any(d.severity == "error" for d in diags)
    return ok, diags

_SORRY_RE = re.compile(r"\bsorry\b")

def _strip_lean_comments(text: str) -> str:


    text = re.sub(r"/-.*?-/[ \t]*", "", text, flags=re.DOTALL)

    text = re.sub(r"--[^\n]*", "", text)
    return text

def count_errors(diagnostics: list[Diagnostic]) -> int:

    return sum(1 for d in diagnostics if d.severity == "error")

def count_sorry(text: str) -> int:

    return len(_SORRY_RE.findall(_strip_lean_comments(text)))

def find_lake_root(start: str | Path) -> Path:

    start = Path(start).resolve()
    d = start if start.is_dir() else start.parent
    for cand in (d, *d.parents):
        if (cand / "lakefile.toml").exists() or (cand / "lakefile.lean").exists():
            return cand
    raise FileNotFoundError(f"no lakefile in any ancestor of {start}")
