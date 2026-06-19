from __future__ import annotations

import re
from pathlib import Path

_DECL_START = re.compile(
    r"^"
    r"(?:(?:noncomputable|unsafe|partial|protected|private)\s+)*"
    r"(?:@\[[^\]]*\]\s*)?"
    r"(?:theorem|lemma|proposition|corollary|def|example|instance|"
    r"inductive|structure|class|abbrev|axiom|opaque|"
    r"elab|macro|syntax|scoped\s+(?:instance|macro|syntax|elab)|"
    r"attribute\s+\[[^\]]*\]\s*(?:theorem|lemma|def)|"
    r"mutual|simproc)\b"
)

_NAMESPACE_END = re.compile(r"^end(?:\s+\S+)?\s*$")

_NL = re.compile(r"\r?\n")

def _line_cnt(text: str) -> int:
    return len(_NL.findall(text)) + (1 if text and not text.endswith("\n") else 0)

def split_if_large_and_resolve(
    file_path: str | Path,
    label: str,
    max_lines: int = 300,
) -> Path:

    fp = Path(file_path)
    text = fp.read_text(encoding="utf-8")
    if _line_cnt(text) <= max_lines:
        return fp

    lines = text.splitlines()

    header_end = 0
    for i, line in enumerate(lines):
        s = line.strip()
        if s and not (s.startswith("import ") or s.startswith("open ")):
            break
        header_end = i + 1
    header = lines[:header_end]

    body_start = len(lines)
    for i in range(header_end, len(lines)):
        if _DECL_START.match(lines[i]):
            body_start = i
            break
    ns_prefix = lines[header_end:body_start]
    body = lines[body_start:]

    boundaries = [i for i, line in enumerate(body) if _DECL_START.match(line)]
    if len(boundaries) <= 1:
        return fp

    ns_close = ""
    for i in range(len(lines) - 1, body_start - 1, -1):
        if _NAMESPACE_END.match(lines[i].strip()):
            ns_close = lines[i]
            break

    overhead = len(header) + len(ns_prefix) + (1 if ns_close else 0)
    limit = max_lines - overhead
    if limit < 1:
        return fp

    groups: list[list[int]] = []
    cur: list[int] = []
    cur_len = 0

    for idx, b in enumerate(boundaries):
        next_b = boundaries[idx + 1] if idx + 1 < len(boundaries) else len(body)
        seg_len = next_b - b
        if cur and cur_len + seg_len > limit:
            groups.append(cur)
            cur = [b]
            cur_len = seg_len
        else:
            cur.append(b)
            cur_len += seg_len
    if cur:
        groups.append(cur)

    if len(groups) <= 1:
        return fp

    stem = fp.stem
    parent = fp.parent
    part_names: list[str] = []

    for gi, group in enumerate(groups):
        part_name = f"{stem}_part{gi + 1}"
        part_path = parent / f"{part_name}.lean"
        chunk: list[str] = list(header)
        if ns_prefix:
            chunk.extend(ns_prefix)
        gi_start = group[0]
        gi_end = boundaries[boundaries.index(group[-1]) + 1] if boundaries.index(group[-1]) + 1 < len(boundaries) else len(body)
        chunk.extend(body[gi_start:gi_end])
        if ns_close:
            chunk.append(ns_close)
        part_path.write_text("\n".join(chunk) + "\n", encoding="utf-8")
        part_names.append(part_name)

    header_text = "\n".join(header)
    import_block = [header_text] if header_text else []
    for pn in part_names:
        import_block.append(f"import {pn}")
    fp.write_text("\n".join(import_block) + "\n", encoding="utf-8")

    label_lower = label.lower()
    for pn in part_names:
        pp = parent / f"{pn}.lean"
        if label_lower in pp.read_text(encoding="utf-8").lower():
            return pp

    return parent / f"{part_names[0]}.lean"
