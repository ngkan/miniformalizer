from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Sequence

GUIDANCE_DIRNAME = "informal_guidance"

_GUIDANCE_SUFFIXES = (".md", ".txt", ".tex")

@dataclass(frozen=True)
class GuidanceFile:


    path: Path
    rel_path: str
    size_bytes: int

def gather_informal_guidance(
    project_dir: str | Path,
    *,
    dirname: str = GUIDANCE_DIRNAME,
    max_files: int | None = None,
    max_chars: int | None = None,
) -> list[GuidanceFile]:

    _ = max_chars
    root = Path(project_dir)
    guidance_dir = root / dirname
    if not guidance_dir.is_dir():
        return []

    candidates = sorted(
        p
        for p in guidance_dir.rglob("*")
        if p.is_file() and p.suffix.lower() in _GUIDANCE_SUFFIXES
    )
    files: list[GuidanceFile] = []
    for f in candidates:
        try:
            stat = f.stat()
        except OSError:
            continue
        try:
            rel = f.relative_to(root)
        except ValueError:
            rel = f
        files.append(
            GuidanceFile(
                path=f,
                rel_path=rel.as_posix(),
                size_bytes=stat.st_size,
            )
        )
        if max_files is not None and len(files) >= max_files:
            break
    return files

def informal_guidance_block(files: Sequence[GuidanceFile] | None) -> str:

    if not files:
        return ""
    lines = [f"- `{f.rel_path}` ({f.size_bytes} bytes)" for f in files]
    return (
        "\n## Informal guidance\n"
        "The workspace contains natural-language material that have a solution, "
        "guidance, or relevant information regarding the Lean statement(s). Read the "
        "specific files that look relevant and use them to help yourself.\n\n"
        + "\n".join(lines)
        + "\n"
    )

def informal_guidance_content_block(
    files: Sequence[GuidanceFile] | None,
    *,
    max_chars_per_file: int = 40_000,
    max_total_chars: int = 160_000,
) -> str:

    if not files:
        return ""
    sections: list[str] = []
    total = 0
    for f in files:
        if total >= max_total_chars:
            sections.append(
                f"\n_(remaining guidance files omitted — budget reached: "
                f"`{f.rel_path}` and any after it)_"
            )
            break
        try:
            text = f.path.read_text(errors="replace")
        except OSError:
            continue
        budget = min(max_chars_per_file, max_total_chars - total)
        truncated = len(text) > budget
        body = text[:budget].rstrip()
        if not body:
            continue
        total += len(body)
        note = "\n… (truncated)" if truncated else ""
        sections.append(f"### `{f.rel_path}`\n{body}{note}")
    if not sections:
        return ""
    return (
        "\n## Informal guidance\n"
        "The workspace provides natural-language material below — an informal "
        "statement, proof sketch, paper, or notes relevant to the target. Use it "
        "to plan the blueprint decomposition; the Lean statements remain "
        "authoritative.\n\n"
        + "\n\n".join(sections)
        + "\n"
    )
