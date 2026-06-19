from __future__ import annotations

import asyncio
import re
import subprocess
import uuid
from dataclasses import asdict, dataclass, field
from pathlib import Path

from .markers import MarkerError, parse_regions

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

_AXIOM_EXPLAIN: dict[str, str] = {
    "sorryAx": "sorry/admit (incomplete proof)",
    "Lean.ofReduceBool": "native_decide (trusts the compiler, bypasses the kernel)",
    "Lean.trustCompiler": "native compiler trust",
    "Lean.Reflection": "unchecked reflection",
}

_AXIOM_DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*axiom\s+([A-Za-z_][\w'.]*)", re.MULTILINE)
_DEPENDS_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
_NO_DEPENDS_RE = re.compile(r"'([^']+)' does not depend on any axioms")

_LEAN_ERR_MARK = re.compile(r":\d+:\d+: error:")
_LEAN_ERR_MSG = re.compile(r":\d+:\d+: error:\s*(.*)")

@dataclass
class ValidationResult:


    solved: bool
    compiled: bool | None
    n_errors: int
    n_sorry: int
    targets: list[str] = field(default_factory=list)
    axiom_deps: dict[str, list[str]] = field(default_factory=dict)
    disallowed_axioms: dict[str, list[str]] = field(default_factory=dict)
    introduced_axioms: list[str] = field(default_factory=list)
    invalid_answer_values: list[str] = field(default_factory=list)
    frozen_intact: bool = True
    markers_intact: bool = True
    error_messages: list[str] = field(default_factory=list)
    violations: list[str] = field(default_factory=list)
    audit_error: str | None = None

    @property
    def ok(self) -> bool:
        return self.solved

    def as_dict(self) -> dict:
        return asdict(self)

    def summary(self) -> str:

        if self.solved:
            return "VALID PROOF — compiles, no sorry, axioms within the trusted set."
        lines = ["INVALID / GAMED PROOF — rejected for:"]
        for v in self.violations:
            lines.append(f"  - {v}")
        if self.audit_error:
            lines.append(f"  (note: axiom audit degraded: {self.audit_error})")
        return "\n".join(lines)

def _strip_comments(text: str) -> str:

    text = re.sub(r"/-.*?-/", " ", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text

def count_sorry(text: str) -> int:

    code = _strip_comments(text)
    return len(re.findall(r"\b(?:sorry|admit)\b", code))

def find_introduced_axioms(text: str) -> list[str]:

    return _AXIOM_DECL_RE.findall(_strip_comments(text))

def parse_targets(text: str) -> list[str]:

    ns_stack: list[str] = []
    scope_stack: list[str | None] = []
    targets: list[str] = []
    for raw in _strip_comments(text).splitlines():
        s = raw.strip()
        m = re.match(r"namespace\s+([\w.]+)", s)
        if m:
            ns_stack.append(m.group(1))
            scope_stack.append(m.group(1))
            continue
        if re.match(r"section\b", s):
            scope_stack.append(None)
            continue
        if re.match(r"end\b", s):
            popped = scope_stack.pop() if scope_stack else None
            if popped is not None and ns_stack and ns_stack[-1] == popped:
                ns_stack.pop()
            elif popped is None:
                pass
            elif ns_stack:
                ns_stack.pop()
            continue
        m3 = re.match(
            r"(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|scoped\s+)*"
            r"(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)",
            s,
        )
        if m3:
            name = m3.group(1)
            targets.append(".".join(ns_stack + [name]) if ns_stack else name)
    return targets

_ALLOWED_ANSWER_VALUES: frozenset[str] = frozenset({"True", "False"})

def find_invalid_answer_values(text: str) -> list[str]:

    try:
        regions = parse_regions(text)
    except MarkerError:
        return []
    found = []
    for r in regions:
        if r.kind != "value":
            continue
        body = text[r.start:r.end].strip()
        if body not in _ALLOWED_ANSWER_VALUES:
            found.append(body)
    return found

def _frozen_skeleton(text: str) -> str | None:

    try:
        regions = parse_regions(text)
    except MarkerError:
        return None
    pieces: list[str] = []
    cursor = 0
    for r in sorted(regions, key=lambda x: x.start):
        pieces.append(text[cursor:r.start])
        cursor = r.end
    pieces.append(text[cursor:])
    return "".join(pieces)

def _parse_axiom_deps(blob: str) -> dict[str, list[str]]:
    deps: dict[str, list[str]] = {}
    for name, lst in _DEPENDS_RE.findall(blob):
        deps[name] = [a.strip() for a in lst.split(",") if a.strip()]
    for name in _NO_DEPENDS_RE.findall(blob):
        deps.setdefault(name, [])
    return deps

async def _audit_via_lake(
    text: str, audit_src: str, project_dir: Path, scratch_dir: Path, timeout: int
) -> tuple[int, list[str], dict[str, list[str]], bool]:

    async def _run(src: str) -> tuple[int, str]:
        tmp = scratch_dir / f".validate_{uuid.uuid4().hex}.lean"
        tmp.write_text(src)
        try:
            proc = await asyncio.to_thread(
                subprocess.run,
                ["lake", "env", "lean", str(tmp)],
                capture_output=True, text=True, timeout=timeout, cwd=str(project_dir),
            )
            return proc.returncode, proc.stdout + "\n" + proc.stderr
        finally:
            tmp.unlink(missing_ok=True)

    rc, out = await _run(text)
    error_messages = [m.strip() for m in _LEAN_ERR_MSG.findall(out)]
    n_errors = len(_LEAN_ERR_MARK.findall(out))

    if rc != 0 and n_errors == 0:
        n_errors = 1
        first = next(
            (ln.strip() for ln in out.splitlines() if "error" in ln.lower() and ln.strip()),
            "lean exited non-zero",
        )
        error_messages.append(first)

    axiom_deps: dict[str, list[str]] = {}
    audit_ran = False
    if n_errors == 0:
        arc, aout = await _run(audit_src)
        audit_ran = arc == 0
        axiom_deps = _parse_axiom_deps(aout)
    return n_errors, error_messages, axiom_deps, audit_ran

async def _audit_via_pantograph(
    server: object, text: str, audit_src: str
) -> tuple[int, list[str], dict[str, list[str]], bool]:

    from pantograph.server import Severity

    from ...common.lean_checker.pantograph_io import split_lean_header

    _, text = split_lean_header(text)
    _, audit_src = split_lean_header(audit_src)

    def _errors(units: object) -> tuple[int, list[str]]:
        n, msgs = 0, []
        for u in units:
            for msg in getattr(u, "messages", []) or []:
                if msg.severity == Severity.ERROR:
                    n += 1
                    pos = getattr(msg, "pos", None)
                    loc = f"L{pos.line}:{pos.column} " if pos else ""
                    msgs.append(f"{loc}{msg.data.strip()}")
        return n, msgs

    units = await server.check_compile_async(text, read_header=False)
    n_errors, error_messages = _errors(units)

    axiom_deps: dict[str, list[str]] = {}
    audit_ran = False
    if n_errors == 0:
        aunits = await server.check_compile_async(audit_src, read_header=False)
        audit_errs, _ = _errors(aunits)
        audit_ran = audit_errs == 0
        blob = "\n".join(
            msg.data for u in aunits for msg in (getattr(u, "messages", []) or [])
        )
        axiom_deps = _parse_axiom_deps(blob)
    return n_errors, error_messages, axiom_deps, audit_ran

async def validate_sketch(
    sketch_path: str | Path,
    *,
    project_dir: str | Path | None,
    server: object | None = None,
    pool: object | None = None,
    original_text: str | None = None,
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
    targets: list[str] | None = None,
    timeout: int = 300,
) -> ValidationResult:

    path = Path(sketch_path)
    try:
        text = path.read_text()
    except (FileNotFoundError, OSError) as exc:
        return ValidationResult(
            solved=False, compiled=None, n_errors=0, n_sorry=0,
            violations=[f"sketch unreadable: {exc}"],
        )

    n_sorry = count_sorry(text)
    introduced = find_introduced_axioms(text)
    invalid_answers = find_invalid_answer_values(text)
    tgts = targets if targets is not None else parse_targets(text)

    markers_intact = True
    try:
        parse_regions(text)
    except MarkerError:
        markers_intact = False

    frozen_intact = True
    if original_text is not None:
        cur, orig = _frozen_skeleton(text), _frozen_skeleton(original_text)

        if cur is not None and orig is not None:
            frozen_intact = cur == orig

    compiled: bool | None = None
    n_errors = 0
    error_messages: list[str] = []
    axiom_deps: dict[str, list[str]] = {}
    audit_ran = False
    audit_error: str | None = None

    if project_dir is not None:
        audit_src = (
            text.rstrip()
            + "\n\n"
            + "\n".join(f"#print axioms {t}" for t in tgts)
            + "\n"
        )
        proj = Path(project_dir)
        try:
            if server is not None:
                try:
                    n_errors, error_messages, axiom_deps, audit_ran = (
                        await _audit_via_pantograph(server, text, audit_src)
                    )
                except Exception as exc:
                    audit_error = f"pantograph: {type(exc).__name__}: {exc}; fell back to lake"
                    n_errors, error_messages, axiom_deps, audit_ran = (
                        await _audit_via_lake(text, audit_src, proj, path.parent, timeout)
                    )
            elif pool is not None:

                async with pool.lease() as leased:
                    if leased is not None:
                        try:
                            n_errors, error_messages, axiom_deps, audit_ran = (
                                await _audit_via_pantograph(leased, text, audit_src)
                            )
                        except Exception as exc:
                            audit_error = f"pantograph: {type(exc).__name__}: {exc}; fell back to lake"
                            n_errors, error_messages, axiom_deps, audit_ran = (
                                await _audit_via_lake(text, audit_src, proj, path.parent, timeout)
                            )
                    else:
                        n_errors, error_messages, axiom_deps, audit_ran = (
                            await _audit_via_lake(text, audit_src, proj, path.parent, timeout)
                        )
            else:
                n_errors, error_messages, axiom_deps, audit_ran = await _audit_via_lake(
                    text, audit_src, proj, path.parent, timeout
                )
            compiled = n_errors == 0
        except Exception as exc:
            audit_error = f"{type(exc).__name__}: {exc}"

    disallowed = {
        decl: sorted(set(deps) - allowed_axioms)
        for decl, deps in axiom_deps.items()
        if set(deps) - allowed_axioms
    }

    audit_incomplete = compiled is True and bool(tgts) and not audit_ran

    violations: list[str] = []
    if compiled is False:
        violations.append(f"{n_errors} Lean error(s)")
    if compiled is None:
        violations.append(f"could not compile to verify ({audit_error or 'no project'})")
    if n_sorry:
        violations.append(f"{n_sorry} sorry/admit in code")
    if introduced:
        violations.append("declares forbidden axiom(s): " + ", ".join(introduced))
    for decl, bad in disallowed.items():
        pretty = ", ".join(_AXIOM_EXPLAIN.get(a, a) for a in bad)
        violations.append(f"`{decl}` depends on disallowed axiom(s): {pretty}")
    if audit_incomplete:
        violations.append("axiom audit could not be completed — soundness unconfirmed")
    if not frozen_intact:
        violations.append("frozen (non-editable) region was modified")
    if not markers_intact:
        violations.append("EVOLVE markers missing or corrupted")
    for val in invalid_answers:
        short = val[:60] + "…" if len(val) > 60 else val
        violations.append(
            f"answer() value '{short}' is not allowed — must be exactly 'True' or 'False'"
        )

    solved = (
        compiled is True
        and not audit_incomplete
        and n_sorry == 0
        and not introduced
        and not disallowed
        and frozen_intact
        and markers_intact
        and not invalid_answers
    )

    return ValidationResult(
        solved=solved,
        compiled=compiled,
        n_errors=n_errors,
        n_sorry=n_sorry,
        targets=tgts,
        axiom_deps=axiom_deps,
        disallowed_axioms=disallowed,
        introduced_axioms=introduced,
        invalid_answer_values=invalid_answers,
        frozen_intact=frozen_intact,
        markers_intact=markers_intact,
        error_messages=error_messages[:20],
        violations=violations,
        audit_error=audit_error,
    )
