from __future__ import annotations

import re
from pathlib import Path

_SORRY_RE = re.compile(r"\bsorry\b")
_DECL_LABEL_RE = re.compile(r"/--\s*(.*?)\s*-/")

def locate_target_hole(file_path: str | Path, label: str) -> tuple[int, int] | None:

    text = Path(file_path).read_text(encoding="utf-8")
    label_lower = label.lower()

    decl_start = _find_declaration_start(text, label_lower)
    if decl_start is None:
        return None

    decl_end = _find_declaration_end(text, decl_start)
    decl_text = text[decl_start:decl_end]

    m = _SORRY_RE.search(decl_text)
    if m is None:
        return None

    prefix = text[:decl_start]
    prefix_lines = prefix.count("\n")
    decl_lines_before = decl_text[: m.start()].count("\n")
    line = prefix_lines + decl_lines_before
    return (line, line + 1)

def _find_declaration_start(text: str, label_lower: str) -> int | None:


    pattern = re.compile(
        r"/--\s*(.*?)\s*-/\s*\n\s*"
        r"(?:(?:noncomputable|unsafe|partial|protected|private)\s+)*"
        r"(?:@\[[^\]]*\]\s*)?"
        r"(?:theorem|lemma|proposition|corollary|def|example|instance|"
        r"inductive|structure|class|abbrev|axiom|opaque)\b",
        re.DOTALL,
    )
    for m in pattern.finditer(text):
        doc_content = m.group(1).lower()
        if label_lower in doc_content or doc_content in label_lower:
            return m.start()
    return None

_DECL_KW = re.compile(
    r"(?:(?:noncomputable|unsafe|partial|protected|private)\s+)*"
    r"(?:@\[[^\]]*\]\s*)?"
    r"(?:theorem|lemma|proposition|corollary|def|example|instance|"
    r"inductive|structure|class|abbrev|axiom|opaque)\b"
)

def _find_declaration_end(text: str, start: int) -> int:


    tail = text[start:]
    own_kw = _DECL_KW.search(tail)
    if own_kw is None:
        return len(text)
    after_own = tail[own_kw.end():]

    next_decl = re.search(
        r"\n(?!(?:  |\t))"
        r"(?:(?:noncomputable|unsafe|partial|protected|private)\s+)*"
        r"(?:@\[[^\]]*\]\s*)?"
        r"(?:theorem|lemma|proposition|corollary|def|example|instance|"
        r"inductive|structure|class|abbrev|axiom|opaque|"
        r"elab|macro|syntax|mutual|simproc|end)\b",
        after_own,
    )
    if next_decl:
        return start + own_kw.end() + next_decl.start()
    return len(text)

def build_goal_prompt(file_path: str | Path, label: str) -> str:

    fp = Path(file_path)
    hole = locate_target_hole(fp, label)
    if hole is None:
        return ""

    text = fp.read_text(encoding="utf-8")
    lines = text.splitlines()

    start = max(0, hole[0] - 5)
    end = min(len(lines), hole[1] + 5)
    context = "\n".join(f"{i + 1}: {lines[i]}" for i in range(start, end))

    return (
        f"\n## Goal context (around line {hole[0] + 1})\n"
        f"```lean\n{context}\n```\n"
        f"Focus your proof on the `sorry` at line {hole[0] + 1}.\n"
    )
