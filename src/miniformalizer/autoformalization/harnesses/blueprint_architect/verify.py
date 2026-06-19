from __future__ import annotations

import json
import re
import shutil
from dataclasses import dataclass
from pathlib import Path
from typing import Awaitable, Callable

from ...common.lean_diagnostics import Diagnostic, count_errors, count_sorry, verify_file
from .blueprint import Blueprint, Diagnosis, Node

_BLOCK_BOUNDARY = re.compile(r"(?m)^(?=@\[[^\]]*\bblueprint\b)")
_DECL_NAME = re.compile(
    r"\b(?:theorem|lemma|def|abbrev|instance|inductive|structure)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)"
)
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
_END_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")

def _namespace_at(text_before: str) -> str:

    stack: list[str] = []
    for line in text_before.splitlines():
        ns = _NAMESPACE_RE.match(line)
        if ns:
            stack.append(ns.group(1))
            continue
        en = _END_RE.match(line)
        if en and stack and stack[-1] == en.group(1):
            stack.pop()
    return ".".join(stack)

def _full_name(prefix: str, short: str) -> str:
    return f"{prefix}.{short}" if prefix else short

@dataclass
class VerifyResult:
    ok: bool
    diagnostics: list[Diagnostic]

    @property
    def n_errors(self) -> int:
        return count_errors(self.diagnostics)

    def summary(self, limit: int = 5) -> str:
        if self.ok:
            return "OK (no errors)"
        errs = [d for d in self.diagnostics if d.severity == "error"][:limit]
        lines = [
            f"  L{d.range.start_line + 1}:{d.range.start_col} {d.message}" for d in errs
        ]
        more = self.n_errors - len(errs)
        if more > 0:
            lines.append(f"  … and {more} more error(s)")
        return f"{self.n_errors} error(s):\n" + "\n".join(lines)

async def verify_blueprint(
    file_path: str | Path,
    *,
    project_dir: str | Path | None = None,
    timeout: float = 180.0,
) -> VerifyResult:

    ok, diags = await verify_file(file_path, project_dir=project_dir, timeout=timeout)
    return VerifyResult(ok=ok, diagnostics=diags)

def block_lean_name(block: str) -> str | None:

    m = _DECL_NAME.search(_strip_lean_comments(block))
    return m.group(1) if m else None

def _strip_lean_comments(text: str) -> str:

    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j == -1 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)

def _is_word_char(c: str) -> bool:

    return c.isalnum() or c in "_'"

_UNICODE_OPERATORS = (
    ("↔", "<->"),
    ("→", "->"),
    ("≤", "<="),
    ("≥", ">="),
    ("∧", "/\\"),
    ("∨", "\\/"),
)
_UNICODE_TYPE_ALIASES = (
    ("ℕ", "Nat"),
    ("ℤ", "Int"),
    ("ℚ", "Rat"),
    ("ℝ", "Real"),
    ("ℂ", "Complex"),
)

def _canon_tokens(s: str) -> str:

    for uni, ascii_ in _UNICODE_OPERATORS:
        s = s.replace(uni, ascii_)
    for uni, ascii_ in _UNICODE_TYPE_ALIASES:
        s = s.replace(uni, ascii_)
    return s

def _canon_spacing(s: str) -> str:

    out: list[str] = []
    n = len(s)
    for i, c in enumerate(s):
        if c == " ":
            prev = s[i - 1] if i > 0 else ""
            nxt = s[i + 1] if i + 1 < n else ""
            if not _is_word_char(prev) or not _is_word_char(nxt):
                continue
        out.append(c)
    return _canon_tokens("".join(out))

def _sig_until_assign(src: str) -> str:

    depth = 0
    bound = len(src)
    i = 0
    while i < len(src):
        c = src[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and src.startswith(":=", i):
            bound = i
            break
        i += 1
    return _canon_spacing(" ".join(src[:bound].split()))

def _body_is_sorry(src: str) -> bool:

    depth = 0
    i = 0
    while i < len(src):
        c = src[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and src.startswith(":=", i):
            return " ".join(src[i + 2 :].split()) == "sorry"
        i += 1
    return False

def statement_prefix(block: str) -> str:

    src = _strip_lean_comments(block)
    m = _DECL_NAME.search(src)
    if m is None:
        return " ".join(src.split())
    return _sig_until_assign(src[m.start() :])

_DECL_KW_NAME = re.compile(
    r"\b(theorem|lemma|def|abbrev|instance|inductive|structure)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)"
)
_THEOREM_KINDS = {"theorem", "lemma"}

_LEADING_MODIFIERS = {
    "noncomputable",
    "private",
    "protected",
    "unsafe",
    "partial",
    "nonrec",
    "scoped",
    "local",
    "mutual",
}

def _decl_start(src: str, kw_pos: int) -> int:

    i = kw_pos
    while True:
        j = i
        while j > 0 and src[j - 1].isspace():
            j -= 1
        k = j
        while k > 0 and (src[k - 1].isalpha() or src[k - 1] == "_"):
            k -= 1
        word = src[k:j]
        standalone = k == 0 or src[k - 1].isspace()
        if standalone and word in _LEADING_MODIFIERS:
            i = k
        else:
            return i

@dataclass(frozen=True)
class DeclSpec:


    kind: str
    name: str
    signature: str
    full_norm: str

    @property
    def pin(self) -> str:

        return self.full_norm if self.kind == "def" else self.signature

def _strip_attributes(src: str) -> str:

    out: list[str] = []
    i, n = 0, len(src)
    while i < n:
        if src.startswith("@[", i):
            depth = 0
            j = i + 1
            while j < n:
                if src[j] == "[":
                    depth += 1
                elif src[j] == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)

def _decl_extents(module_text: str) -> list[tuple[str, str, str]]:

    src = _strip_attributes(_strip_lean_comments(module_text))
    matches = list(_DECL_KW_NAME.finditer(src))
    starts = [_decl_start(src, m.start()) for m in matches]
    out: list[tuple[str, str, str]] = []
    for i, m in enumerate(matches):

        end = starts[i + 1] if i + 1 < len(matches) else len(src)
        extent = _canon_spacing(" ".join(src[starts[i] : end].split()))
        out.append((m.group(1), m.group(2), extent))
    return out

def module_decl_specs(module_text: str) -> list[DeclSpec]:

    specs: list[DeclSpec] = []
    for keyword, name, extent in _decl_extents(module_text):
        if keyword in _THEOREM_KINDS:
            kind = "theorem"
        elif _body_is_sorry(extent):

            kind = "placeholder"
        else:
            kind = "def"
        specs.append(
            DeclSpec(
                kind=kind,
                name=name,
                signature=_sig_until_assign(extent),
                full_norm=extent,
            )
        )
    return specs

def pinned_spec_problems(specs: list[DeclSpec], module_text: str) -> list[str]:

    extents = _decl_extents(module_text)
    sigs = {_sig_until_assign(e) for _, _, e in extents}
    fulls = {e for _, _, e in extents}
    problems: list[str] = []
    for spec in specs:
        if spec.kind == "theorem":
            if spec.signature not in sigs:
                problems.append(
                    f"the original theorem `{spec.name}` must keep its exact "
                    f"statement:\n  {spec.signature}"
                )
        elif spec.kind == "placeholder":
            if spec.signature not in sigs:
                problems.append(
                    f"the placeholder `{spec.name}` must keep its exact "
                    f"signature (you may fill in its body, but must not rename "
                    f"or retype it):\n  {spec.signature}"
                )
        elif spec.full_norm not in fulls:
            problems.append(
                f"the original definition `{spec.name}` must be kept verbatim "
                "(signature AND body) — it is part of the problem statement"
            )
    return problems

def save_pinned_specs(path: str | Path, specs: list[DeclSpec]) -> None:

    payload = [
        {
            "kind": s.kind,
            "name": s.name,
            "signature": s.signature,
            "full_norm": s.full_norm,
        }
        for s in specs
    ]
    Path(path).write_text(json.dumps(payload, indent=2) + "\n")

def load_pinned_specs(path: str | Path) -> list[DeclSpec]:

    p = Path(path)
    if not p.exists():
        return []
    try:
        data = json.loads(p.read_text())
    except (json.JSONDecodeError, OSError):
        return []
    if not isinstance(data, list):
        return []
    specs: list[DeclSpec] = []
    for d in data:
        try:
            specs.append(
                DeclSpec(
                    kind=d["kind"],
                    name=d["name"],
                    signature=d["signature"],
                    full_norm=d["full_norm"],
                )
            )
        except (KeyError, TypeError):
            continue
    return specs

DIAG_RE = re.compile(r"^\s*--\s*DIAGNOSIS:\s*(\w+)", re.IGNORECASE)
REASON_RE = re.compile(r"^\s*--\s*REASON:\s*(.*)", re.IGNORECASE)
DEPENDENCIES_RE = re.compile(r"^\s*--\s*(?:DEPENDENCIES|LEMMAS):\s*(.*)", re.IGNORECASE)
CEX_RE = re.compile(r"^\s*--\s*COUNTEREXAMPLE:\s*(.*)", re.IGNORECASE)
ATTEMPTS_RE = re.compile(r"^\s*--\s*ATTEMPTS:\s*(\d+)", re.IGNORECASE)
_DIAG_LINE_RE = re.compile(
    r"^\s*--\s*(?:DIAGNOSIS|REASON|DEPENDENCIES|LEMMAS|COUNTEREXAMPLE|ATTEMPTS):",
    re.IGNORECASE,
)
DIAG_CONT_RE = re.compile(r"^\s*--\s{2,}(.*)")

def strip_diagnosis(block: str) -> str:

    return "\n".join(
        ln
        for ln in block.splitlines()
        if not _DIAG_LINE_RE.match(ln) and not DIAG_CONT_RE.match(ln)
    ) + ("\n" if block.endswith("\n") else "")

def parse_block_diagnosis(block: str) -> tuple[Diagnosis | None, int]:

    status: str | None = None
    reason = ""
    deps: list[str] = []
    cex = ""
    attempts = 0
    acc_field: str | None = None
    for ln in block.splitlines():
        if (m := DIAG_RE.match(ln)) is not None:
            status = m.group(1)
            acc_field = None
        elif (m := REASON_RE.match(ln)) is not None:
            reason = m.group(1).strip()
            acc_field = "reason"
        elif (m := DEPENDENCIES_RE.match(ln)) is not None:
            deps = [s.strip() for s in m.group(1).split(",") if s.strip()]
            acc_field = None
        elif (m := CEX_RE.match(ln)) is not None:
            cex = m.group(1).strip()
            acc_field = "cex"
        elif (m := ATTEMPTS_RE.match(ln)) is not None:
            attempts = int(m.group(1))
            acc_field = None
        elif (m := DIAG_CONT_RE.match(ln)) is not None:
            cont = m.group(1).strip()
            if acc_field == "reason":
                reason += "\n" + cont
            elif acc_field == "cex":
                cex += "\n" + cont
    if status is None:
        return None, attempts
    kind = "statement_wrong" if "wrong" in status.lower() else "proof_too_hard"
    return (
        Diagnosis(
            status=kind,
            reason=reason,
            suggested_lemmas=deps,
            counterexample=cex,
        ),
        attempts,
    )

def _attr_end(text: str) -> int:

    stripped = text.lstrip()
    if not stripped.startswith("@["):
        return 0
    i = (len(text) - len(stripped)) + 1
    depth = 0
    n = len(text)
    while i < n:
        if text.startswith("/-", i):
            d = 0
            while i < n:
                if text.startswith("/-", i):
                    d += 1
                    i += 2
                elif text.startswith("-/", i):
                    d -= 1
                    i += 2
                    if d == 0:
                        break
                else:
                    i += 1
            continue
        c = text[i]
        if c == "[":
            depth += 1
        elif c == "]":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return 0

def _comment_lines(label: str, value: str) -> list[str]:

    parts = value.splitlines()
    if not parts:
        return []
    out = [f"-- {label}: {parts[0].strip()}"]
    for tail in parts[1:]:
        out.append(f"--   {tail.strip()}")
    return out

def inject_diagnosis(block: str, diag: Diagnosis, attempts: int = 0) -> str:

    base = strip_diagnosis(block)
    lines = [f"-- DIAGNOSIS: {diag.status}"]
    if diag.reason:
        lines += _comment_lines("REASON", diag.reason)
    if diag.suggested_lemmas:
        lines.append("-- DEPENDENCIES: " + ", ".join(diag.suggested_lemmas))
    if diag.counterexample:
        lines += _comment_lines("COUNTEREXAMPLE", diag.counterexample)
    if attempts > 0:
        lines.append(f"-- ATTEMPTS: {attempts}")
    header = "\n".join(lines) + "\n"

    pos = _attr_end(base)
    if pos == 0:
        return header + base

    rest = base[pos:]
    nl = rest.find("\n")
    if nl != -1 and rest[:nl].strip() == "":
        insert_at = pos + nl + 1
        return base[:insert_at] + header + base[insert_at:]
    return base[:pos] + "\n" + header + rest.lstrip(" ")

_BANNED_TOKEN = re.compile(r"\b(axiom|native_decide|unsafe|sorryAx)\b")

_BANNED_DIRECTIVE = re.compile(r"(?m)^\s*(import|set_option|open)\b")
_DECL_KEYWORD = re.compile(
    r"\b(theorem|lemma|def|abbrev|instance|inductive|structure)\s+"
    r"[A-Za-z_][A-Za-z0-9_'.]*"
)
_STATEMENT_PART = re.compile(r"\bstatement\s*:=")

def banned_proof_token(text: str) -> str | None:

    m = _BANNED_TOKEN.search(_strip_lean_comments(text))
    return m.group(1) if m else None

PROVED_MARKER = "-- PROVED: proof elided; the system re-attaches the stored proof"

def _proof_cut(block: str) -> int:

    i = _attr_end(block)
    n = len(block)
    depth = 0
    while i < n:
        if block.startswith("/-", i):
            d = 0
            while i < n:
                if block.startswith("/-", i):
                    d += 1
                    i += 2
                elif block.startswith("-/", i):
                    d -= 1
                    i += 2
                    if d == 0:
                        break
                else:
                    i += 1
            continue
        if block.startswith("--", i):
            j = block.find("\n", i)
            i = n if j == -1 else j
            continue
        c = block[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and block.startswith(":=", i):
            return i
        i += 1
    return -1

def _elide_proof(block: str, parents: list[str]) -> str:

    cut = _proof_cut(block)
    if cut == -1:
        return block
    uses = ", ".join(parents)
    return (
        block[:cut].rstrip()
        + f" := by\n  {PROVED_MARKER}\n  sorry_using [{uses}]\n\n"
    )

def reconcile_elided_markers(module_text: str) -> str:

    prelude, blocks, order = split_blocks(module_text)
    if not any(PROVED_MARKER in b for b in blocks.values()):
        return module_text
    diag = Diagnosis(
        status="proof_too_hard",
        reason=(
            "Stored proof invalidated during refinement: a dependency was "
            "restated, so the cached proof no longer applies. Re-prove this node."
        ),
    )
    out = dict(blocks)
    for name, block in blocks.items():
        if PROVED_MARKER not in block:
            continue
        stripped = "\n".join(
            ln for ln in block.splitlines() if ln.strip() != PROVED_MARKER
        ) + ("\n" if block.endswith("\n") else "")
        out[name] = inject_diagnosis(stripped, diag)
    return _reassemble(prelude, out, order)

def context_parent_block(block: str) -> str:

    src = _strip_lean_comments(block)
    m = _DECL_KW_NAME.search(src)
    if m is None or m.group(1) not in _THEOREM_KINDS:
        return block
    cut = _proof_cut(block)
    if cut == -1:
        return block
    return block[:cut].rstrip() + " := sorry\n"

def render_skeleton(module_text: str, bp: Blueprint) -> str:

    prelude, blocks, order = split_blocks(module_text)
    elidable: dict[str, Node] = {}
    for node in bp.nodes:
        if node.is_proven and node.has_proof:
            for name in node.lean_names:
                elidable[name] = node
    out = dict(blocks)
    for name in order:
        node = elidable.get(name)
        if node is None:
            continue
        parents: list[str] = []
        for label in node.proof_uses:
            parent = bp.by_label(label)
            for pname in parent.lean_names if parent is not None else [label]:
                if pname not in parents:
                    parents.append(pname)
        out[name] = _elide_proof(blocks[name], parents)
    return _reassemble(prelude, out, order)

def node_shape_problems(module_text: str) -> list[str]:

    problems: list[str] = []
    _, blocks, order = split_blocks(module_text)
    for name in order:
        block = blocks[name]
        src = _strip_lean_comments(strip_diagnosis(block))
        decls = _DECL_NAME.findall(src)
        if not decls:
            continue
        if len(decls) > 1:
            problems.append(
                f"`{name}`: a block must hold exactly ONE declaration, found "
                f"{', '.join(decls)} — tag every declaration with its own "
                "`@[blueprint …]`, or fold helpers into the proof via `have`."
            )
        keyword = _DECL_KEYWORD.search(src).group(1)
        attr = block[: _attr_end(block)]
        short = name.rsplit(".", 1)[-1]
        if not attr.lstrip().startswith("@["):
            problems.append(
                f"`{short}` is not tagged `@[blueprint …]`. Every top-level "
                "declaration — including the target theorem — must be a "
                "blueprint node with a `(statement := /-- … -/)` attribute."
            )
            continue
        if not _STATEMENT_PART.search(attr):
            problems.append(
                f"`{name}`: the @[blueprint] attribute lacks "
                "`(statement := /-- … -/)`"
            )
        if keyword in ("theorem", "lemma"):

            if not node_sorry_free(block) and "sorry_using" not in src:
                problems.append(
                    f"`{name}`: an unproven body must be "
                    "`:= by sorry_using [parents]` (or `sorry_using []`), "
                    "not a bare `sorry`"
                )
        elif not node_sorry_free(block):
            problems.append(
                f"`{name}`: definitions get a real, sorry-free body — "
                "no `sorry` / `sorry_using`"
            )
    return problems

def validate_node_block(
    block: str, canonical_block: str, lean_name: str
) -> str | None:

    src = _strip_lean_comments(block)
    decls = _DECL_NAME.findall(src)
    if not decls:
        return (
            "Your block contains no Lean declaration. Return the single "
            f"`@[blueprint ...]` block for `{lean_name}`."
        )
    if len(decls) > 1:
        return (
            f"Your block must contain exactly ONE declaration ({lean_name}); "
            f"found {', '.join(decls)}. Fold helper facts into the proof with "
            "`have` / `let` instead of separate declarations."
        )
    if decls[0].rsplit(".", 1)[-1] != lean_name.rsplit(".", 1)[-1]:
        return (
            f"The declaration must be `{lean_name}`, but your block declares "
            f"`{decls[0]}`."
        )
    banned = _BANNED_TOKEN.search(src)
    if banned:
        return (
            f"`{banned.group(1)}` is forbidden — prove the statement honestly "
            "or emit a `-- DIAGNOSIS:` header."
        )
    directive = _BANNED_DIRECTIVE.search(src)
    if directive:
        kw = directive.group(1)
        hint = (
            " — refer to lemmas by their fully-qualified name instead "
            "(e.g. `Int.natAbs_mul`)"
            if kw == "open"
            else " — return only the single `@[blueprint ...]` declaration"
        )
        return (
            f"Your block contains a module-level `{kw}` directive, which is not "
            f"allowed: each node is verified in the module's fixed prelude{hint}."
        )
    if canonical_block.strip():
        want = statement_prefix(canonical_block)
        got = statement_prefix(block)
        if want and got != want:
            return (
                "You changed the statement/signature. Keep it exactly as "
                f"given and prove that:\n  {want}"
            )
    return None

def _mask_comments_attrs(src: str) -> str:

    out = list(src)
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth:
            if src.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
            else:
                if src[i] != "\n":
                    out[i] = " "
                i += 1
            continue
        if src.startswith("/-", i):
            depth += 1
            out[i] = out[i + 1] = " "
            i += 2
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                out[i] = " "
                i += 1
        elif src.startswith("@[", i):
            bracket = 0
            while i < n:
                c = src[i]
                if c == "[":
                    bracket += 1
                elif c == "]":
                    bracket -= 1
                if c != "\n":
                    out[i] = " "
                i += 1
                if bracket == 0 and c == "]":
                    break
        else:
            i += 1
    return "".join(out)

def _decl_chunk_starts(chunk: str) -> list[int]:

    masked = _mask_comments_attrs(chunk)
    starts: list[int] = []
    for m in _DECL_KW_NAME.finditer(masked):
        start = _decl_start(masked, m.start())
        if not starts or start > starts[-1]:
            starts.append(start)
    return starts

def _split_decl_chunks(chunk: str) -> list[str]:

    starts = _decl_chunk_starts(chunk)
    if len(starts) <= 1:
        return [chunk]
    pieces: list[str] = []
    prev = 0
    for cut in starts[1:]:
        pieces.append(chunk[prev:cut])
        prev = cut
    pieces.append(chunk[prev:])
    return pieces

def split_blocks(body: str) -> tuple[str, dict[str, str], list[str]]:

    parts = _BLOCK_BOUNDARY.split(body)
    prelude = parts[0]
    blocks: dict[str, str] = {}
    order: list[str] = []
    seen = prelude
    for chunk in parts[1:]:
        for piece in _split_decl_chunks(chunk):
            short = block_lean_name(piece)
            if short is None:

                prelude = prelude + piece
                seen += piece
                continue
            name = _full_name(_namespace_at(seen), short)
            blocks[name] = piece
            order.append(name)
            seen += piece
    return prelude, blocks, order

def _reassemble(prelude: str, blocks: dict[str, str], order: list[str]) -> str:

    out = prelude.rstrip("\n")
    for name in order:
        block = blocks[name].strip("\n")
        if not out:
            out = block
            continue
        glued = out.rstrip().endswith("-/")
        out += ("\n" if glued else "\n\n") + block
    return out + "\n"

LEAN_OPTIONS = """\
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option relaxedAutoImplicit false
set_option autoImplicit false

set_option pp.fullNames true
set_option pp.structureInstances true
set_option pp.instanceTypes true
set_option pp.coercions.types true
set_option pp.funBinderTypes true
set_option pp.letVarTypes true
set_option pp.piBinderTypes true
set_option pp.numericTypes true
set_option pp.mvars.withType true
set_option pp.deepTerms true
set_option pp.maxSteps 10000

set_option maxHeartbeats 400000"""

_RULE = "━" * 6
_OPTIONS_BEGIN = (
    f"-- {_RULE} BLUEPRINT OPTIONS BEGIN — frozen prelude (imports above + options "
    f"below), managed by the harness; DO NOT EDIT {_RULE}"
)
_OPTIONS_END = (
    f"-- {_RULE} BLUEPRINT OPTIONS END — your editable blueprint nodes start below "
    f"{_RULE}"
)

_OPTIONS_REGION_RE = re.compile(
    r"(?m)^[^\n]*BLUEPRINT[ \t]+(?:PRELUDE|OPTIONS)[ \t]+BEGIN\b"
    r".*?"
    r"BLUEPRINT[ \t]+(?:PRELUDE|OPTIONS)[ \t]+END\b[^\n]*\n?",
    re.DOTALL,
)
_SET_OPTION_LINE = re.compile(r"(?m)^[ \t]*set_option\b[^\n]*\n?")
_OPTION_RE = re.compile(r"(?m)^[ \t]*set_option[ \t]+([\w.]+)[ \t]+(.+?)[ \t]*$")

_IMPORT_DECL_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\b")
_IMPORT_STRIP_RE = re.compile(
    r"(?m)^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import\b[^\n]*\n?"
)
_MODULE_MARKER_LINE = re.compile(r"(?m)^[ \t]*module[ \t]*$\n?")

_RESOURCE_OPTIONS = frozenset(
    {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats",
     "synthInstance.maxSize"}
)

_FILE_WINS_OPTIONS = frozenset({"autoImplicit", "relaxedAutoImplicit"})

def _parse_options(text: str) -> dict[str, str]:

    return {m.group(1): m.group(2).strip() for m in _OPTION_RE.finditer(text)}

def _max_int(a: str, b: str) -> str:

    try:
        return str(max(int(a), int(b)))
    except ValueError:
        return a

def reconcile_options(file_text: str, canonical: str = LEAN_OPTIONS) -> str:

    file_opts = _parse_options(file_text)
    canon_names: set[str] = set()
    lines: list[str] = []
    for raw in canonical.splitlines():
        m = _OPTION_RE.match(raw)
        if m is None:
            lines.append(raw)
            continue
        name, value = m.group(1), m.group(2).strip()
        canon_names.add(name)
        if name in file_opts:
            if name in _RESOURCE_OPTIONS:
                value = _max_int(value, file_opts[name])
            elif name in _FILE_WINS_OPTIONS:
                value = file_opts[name]
        lines.append(f"set_option {name} {value}")
    extra = [n for n in file_opts if n not in canon_names]
    if extra:
        lines += ["", "-- carried over from the input file"]
        lines += [f"set_option {n} {file_opts[n]}" for n in extra]
    return "\n".join(lines)

def extract_header(module_text: str) -> str:

    header: list[str] = []
    in_block = False
    for line in _OPTIONS_REGION_RE.sub("", module_text).splitlines():
        s = line.strip()
        if in_block:
            header.append(line)
            if "-/" in line:
                in_block = False
            continue
        if s == "" or s.startswith("--"):
            header.append(line)
            continue
        if s.startswith("/-"):
            header.append(line)
            if "-/" not in s[2:]:
                in_block = True
            continue
        if s == "module" or _IMPORT_DECL_RE.match(line):
            header.append(line)
            continue
        break
    while header and header[-1].strip() == "":
        header.pop()
    return "\n".join(header)

def normalize_prelude(
    module_text: str, options: str = LEAN_OPTIONS, *, header: str | None = None
) -> str:


    text = _OPTIONS_REGION_RE.sub("", module_text)
    stripped = _SET_OPTION_LINE.sub("", text)
    if header is not None:

        body = _MODULE_MARKER_LINE.sub("", _IMPORT_STRIP_RE.sub("", stripped))
        block = [_OPTIONS_BEGIN, options, _OPTIONS_END]
        rebuilt = "\n".join(
            [*header.splitlines(), "", *block, "", body.lstrip("\n").rstrip("\n")]
        )
        return rebuilt + ("\n" if module_text.endswith("\n") else "")
    lines = stripped.splitlines()
    n = len(lines)
    i = 0
    if i < n and lines[i].strip() == "module":
        i += 1

    last_import = i
    j = i
    while j < n:
        s = lines[j].strip()
        if s.startswith("import "):
            j += 1
            last_import = j
        elif s == "":
            j += 1
        else:
            break
    head = lines[:last_import]
    tail = lines[last_import:]
    while tail and tail[0].strip() == "":
        tail.pop(0)
    block = [_OPTIONS_BEGIN, options, _OPTIONS_END]
    rebuilt = "\n".join([*head, "", *block, "", *tail])
    return rebuilt + ("\n" if module_text.endswith("\n") else "")

def strip_managed_prelude(module_text: str) -> str:

    text = _OPTIONS_REGION_RE.sub("", module_text)
    text = _SET_OPTION_LINE.sub("", text)
    text = _MODULE_MARKER_LINE.sub("", _IMPORT_STRIP_RE.sub("", text))
    return text.lstrip("\n")

def prelude_set_option_problems(
    module_text: str, options: str = LEAN_OPTIONS
) -> list[str]:

    allowed = {
        ln.strip()
        for ln in options.splitlines()
        if ln.strip().startswith("set_option")
    }
    prelude, _, _ = split_blocks(module_text)
    offending = [
        ln.strip()
        for ln in prelude.splitlines()
        if ln.strip().startswith("set_option") and ln.strip() not in allowed
    ]
    if not offending:
        return []
    return [
        "Do not set Lean options yourself — the harness injects a fixed "
        "`set_option` prelude automatically. Remove: " + "; ".join(offending)
    ]

def prelude_import_problems(module_text: str, header: str = "") -> list[str]:

    allowed = {
        ln.strip() for ln in header.splitlines() if _IMPORT_DECL_RE.match(ln)
    }
    prelude, _, _ = split_blocks(module_text)
    offending = [
        ln.strip()
        for ln in prelude.splitlines()
        if _IMPORT_DECL_RE.match(ln) and ln.strip() not in allowed
    ]
    if not offending:
        return []
    return [
        "Do not write `import` lines yourself — the harness injects the module's "
        "fixed import header automatically (`open`/`namespace` lines are still "
        "yours to write). Remove: " + "; ".join(offending)
    ]

def node_sorry_free(block: str) -> bool:

    stripped = re.sub(r"\bsorry_using\b", "sorry", block)
    return count_sorry(stripped) == 0 and re.search(r"\badmit\b", stripped) is None

@dataclass
class CommitResult:
    committed: list[str]
    rejected: list[str]
    final_ok: bool

async def commit_bodies(
    canonical: str | Path,
    proved: dict[str, str],
    *,
    project_dir: str | Path | None = None,
    timeout: float = 180.0,
    verify: Callable[[Path], Awaitable[VerifyResult]] | None = None,
) -> CommitResult:

    canonical = Path(canonical)

    async def _verify(path: Path) -> VerifyResult:
        if verify is not None:
            return await verify(path)
        return await verify_blueprint(path, project_dir=project_dir, timeout=timeout)

    original = canonical.read_text()
    prelude, blocks, order = split_blocks(original)

    candidates = {n: b for n, b in proved.items() if n in blocks}
    if not candidates:
        res = await _verify(canonical)
        return CommitResult(committed=[], rejected=[], final_ok=res.ok)

    trial = dict(blocks)
    trial.update(candidates)
    canonical.write_text(_reassemble(prelude, trial, order))
    res = await _verify(canonical)
    if res.ok:
        return CommitResult(committed=list(candidates), rejected=[], final_ok=True)

    canonical.write_text(original)
    committed: list[str] = []
    rejected: list[str] = []
    accepted = dict(blocks)
    for name, new_block in candidates.items():
        probe = dict(accepted)
        probe[name] = new_block
        canonical.write_text(_reassemble(prelude, probe, order))
        res = await _verify(canonical)
        if res.ok:
            accepted = probe
            committed.append(name)
        else:
            rejected.append(name)
    canonical.write_text(_reassemble(prelude, accepted, order))
    final = await _verify(canonical)
    return CommitResult(committed=committed, rejected=rejected, final_ok=final.ok)

def snapshot(path: str | Path) -> str:

    return Path(path).read_text()

def restore(path: str | Path, text: str) -> None:
    Path(path).write_text(text)

def backup_copy(path: str | Path, dest: str | Path) -> Path:
    dest = Path(dest)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(path, dest)
    return dest
