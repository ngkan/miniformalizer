from __future__ import annotations

import re
from collections import Counter
from dataclasses import dataclass

_DECL_RE = re.compile(
    r"(?m)^"
    r"(?P<indent>[ \t]*)"
    r"(?:(?:noncomputable|partial|protected|private)\s+)*"
    r"(?:@\[[^\]]*\]\s*)?"
    r"(?P<kind>theorem|lemma|proposition|corollary|def|abbrev|instance|"
    r"inductive|structure|class)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)"
)
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
_HEADER_END_RE = re.compile(r"\s:=")
_FORBIDDEN_RE = re.compile(
    r"\b(?:admit|axiom|opaque|unsafe|native_decide|sorryAx)\b"
)

@dataclass(frozen=True)
class LeanIntegrityReport:


    ok: bool
    errors: list[str]

    @property
    def error(self) -> str | None:
        if self.ok:
            return None
        return "Lean integrity failed: " + "; ".join(self.errors[:3])

def check_lean_integrity(before: str, after: str) -> LeanIntegrityReport:

    before_headers = declaration_headers(before)
    after_headers = declaration_headers(after)
    errors: list[str] = []

    for name, header in before_headers.items():
        new_header = after_headers.get(name)
        if new_header is None:
            errors.append(f"missing original declaration {name}")
        elif new_header != header:
            errors.append(f"changed declaration header {name}")

    before_forbidden = _forbidden_counts(before)
    after_forbidden = _forbidden_counts(after)
    for token, count in sorted(after_forbidden.items()):
        delta = count - before_forbidden.get(token, 0)
        if delta > 0:
            errors.append(f"introduced forbidden token {token} ({delta})")

    return LeanIntegrityReport(ok=not errors, errors=errors)

def declaration_headers(text: str) -> dict[str, str]:

    starts = list(_DECL_RE.finditer(text))
    headers: dict[str, str] = {}
    for index, match in enumerate(starts):
        start = match.start()
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        block = text[start:end]
        name = _qualified_name(text[:start], match.group("name"))
        headers[name] = _normalize_header(_declaration_header(block))
    return headers

def _declaration_header(block: str) -> str:
    match = _HEADER_END_RE.search(block)
    if match is None:
        return block
    return block[: match.start()]

def _normalize_header(header: str) -> str:
    header = re.sub(r"/-.*?-/", " ", header, flags=re.DOTALL)
    header = re.sub(r"--[^\n]*", " ", header)

    return re.sub(r"\s+", "", header)

def _qualified_name(text_before: str, name: str) -> str:
    stack: list[str] = []
    for line in text_before.splitlines():
        ns = _NAMESPACE_RE.match(line)
        if ns:
            stack.append(ns.group(1))
            continue
        en = _END_RE.match(line)
        if en:
            if stack and (en.group(1) is None or stack[-1] == en.group(1)):
                stack.pop()
    return ".".join([*stack, name]) if stack else name

def _forbidden_counts(text: str) -> Counter[str]:
    stripped = re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL)
    stripped = re.sub(r"--[^\n]*", " ", stripped)
    return Counter(match.group(0) for match in _FORBIDDEN_RE.finditer(stripped))
