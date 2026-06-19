from __future__ import annotations

import asyncio
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path
from typing import Iterable

from .agents.error_fixer import build_error_fixer
from .agents.sketcher import build_sketcher
from ....agent_sdk.mcp import MCPToolset
from ....agent_sdk.runner import run_agent
from ....project_setup import setup_lean_project
from ....tools.lean import lean_lsp_mcp_toolset, lean4_skill_toolset
from ....schema import (
    FormalizationState,
    LatexManifest,
    LatexStatement,
    StageState,
)

_IDENT_BAD = re.compile(r"[^A-Za-z0-9_]")

def _lean_ident(name: str, *, fallback: str) -> str:

    cleaned = _IDENT_BAD.sub("_", name).strip("_")
    cleaned = re.sub(r"_+", "_", cleaned)
    if not cleaned or not cleaned[0].isalpha():
        cleaned = (fallback + ("_" + cleaned if cleaned else "")).strip("_")
    return cleaned or fallback

def _module_name(section: str, *, index: int) -> str:

    if not section.strip():
        return f"Section{index:02d}"
    words = re.findall(r"[A-Za-z0-9]+", section)
    cap = "".join(w[:1].upper() + w[1:] for w in words)
    cap = _IDENT_BAD.sub("", cap)
    if not cap or not cap[0].isalpha():
        cap = f"Section{index:02d}"
    return cap

def _derive_lean_name(stmt: LatexStatement) -> str:

    seed = stmt.extracted_latex_labels[0] if stmt.extracted_latex_labels else stmt.name
    return _lean_ident(seed, fallback=f"stmt_{stmt.index}")

def _label_to_index(manifest: LatexManifest) -> dict[str, int]:

    out: dict[str, int] = {}
    for s in manifest.statements:
        out[s.name] = s.index
        for lbl in s.extracted_latex_labels:
            out[lbl] = s.index
    return out

def _deps_filtered(
    stmt: LatexStatement,
    *,
    include_proof: bool,
    lookup: dict[str, int],
) -> list[int]:

    out: list[int] = []
    for d in stmt.dependencies:
        if not include_proof and d.kind == "proof":
            continue
        idx = lookup.get(d.name)
        if idx is not None and idx != stmt.index:
            out.append(idx)
    return out

def topological_order(
    manifest: LatexManifest,
    *,
    include_proof_deps: bool,
) -> list[LatexStatement]:

    lookup = _label_to_index(manifest)
    stmts = {s.index: s for s in manifest.statements}
    deps: dict[int, set[int]] = {
        i: set(_deps_filtered(s, include_proof=include_proof_deps, lookup=lookup))
        for i, s in stmts.items()
    }
    indeg: dict[int, int] = {i: len(deps[i]) for i in stmts}
    rdeps: dict[int, set[int]] = defaultdict(set)
    for i, ds in deps.items():
        for j in ds:
            rdeps[j].add(i)

    ready = sorted(i for i, d in indeg.items() if d == 0)
    out: list[LatexStatement] = []
    while ready:
        i = ready.pop(0)
        out.append(stmts[i])
        for j in sorted(rdeps[i]):
            indeg[j] -= 1
            if indeg[j] == 0:
                ready.append(j)
        ready.sort()

    if len(out) < len(stmts):

        seen = {s.index for s in out}
        for i in sorted(stmts):
            if i not in seen:
                out.append(stmts[i])
    return out

def _section_key(stmt: LatexStatement) -> str:

    c = stmt.context
    if c.section or c.section_number:
        return f"{c.section_number or ''}|{c.section or ''}"
    if c.chapter:
        return f"{c.chapter_number or ''}|{c.chapter or ''}"
    return ""

def bucket_by_section(
    stmts: Iterable[LatexStatement],
) -> list[tuple[str, list[LatexStatement]]]:

    buckets: dict[str, list[LatexStatement]] = {}
    for s in stmts:
        buckets.setdefault(_section_key(s), []).append(s)
    return list(buckets.items())

def section_topological_order(
    section_buckets: list[tuple[str, list[LatexStatement]]],
    *,
    stmt_to_section: dict[int, str],
    include_proof_deps: bool,
    lookup: dict[str, int],
    stmts_by_index: dict[int, LatexStatement],
) -> list[tuple[str, list[LatexStatement]]]:

    sections = [key for key, _ in section_buckets]
    bucket_by_key = dict(section_buckets)

    sec_deps: dict[str, set[str]] = {s: set() for s in sections}
    for key, members in section_buckets:
        for stmt in members:
            for d in stmt.dependencies:
                if not include_proof_deps and d.kind == "proof":
                    continue
                idx = lookup.get(d.name)
                if idx is None:
                    continue
                other_sec = stmt_to_section.get(idx)
                if other_sec is None or other_sec == key:
                    continue
                sec_deps[key].add(other_sec)

    indeg = {s: len(sec_deps[s]) for s in sections}
    rdeps: dict[str, set[str]] = defaultdict(set)
    for s, ds in sec_deps.items():
        for t in ds:
            rdeps[t].add(s)

    pos = {s: i for i, s in enumerate(sections)}
    ready = sorted((s for s in sections if indeg[s] == 0), key=pos.get)
    ordered: list[str] = []
    while ready:
        s = ready.pop(0)
        ordered.append(s)
        for t in sorted(rdeps[s], key=pos.get):
            indeg[t] -= 1
            if indeg[t] == 0:
                ready.append(t)
        ready.sort(key=pos.get)

    if len(ordered) < len(sections):
        seen = set(ordered)
        for s in sections:
            if s not in seen:
                ordered.append(s)

    return [(s, bucket_by_key[s]) for s in ordered]

_KIND_TO_KEYWORD = {
    "definition": "def",
    "def": "def",
    "theorem": "theorem",
    "thm": "theorem",
    "lemma": "theorem",
    "lem": "theorem",
    "proposition": "theorem",
    "prop": "theorem",
    "corollary": "theorem",
    "cor": "theorem",
    "instance": "instance",
}

def _format_section_brief(
    section_title: str,
    module_stem: str,
    project_name: str,
    states: list[FormalizationState],
    stmts: list[LatexStatement],
    *,
    sibling_imports: list[str],
    cross_section_deps_per_stmt: list[list[tuple[str, str]]],
) -> str:

    decls: list[str] = []
    for state, stmt, cross in zip(states, stmts, cross_section_deps_per_stmt):
        kw = _KIND_TO_KEYWORD.get(stmt.env.lower(), "theorem")
        dep_str = ", ".join(d.name for d in stmt.dependencies if d.kind == "statement") or "(none)"
        cross_str = (
            ", ".join(f"{name} (in {mod})" for name, mod in cross) if cross else "(none)"
        )
        decls.append(
            f"### {state.lean_name}  ({stmt.name} — role={stmt.role}, env={stmt.env}, lean kw=`{kw}`)\n"
            f"Statement deps: {dep_str}\n"
            f"Cross-section deps to reference by Lean name: {cross_str}\n"
            f"LaTeX:\n```latex\n{stmt.content.strip()}\n```"
        )

    imports_block = (
        "\n".join(f"  - {imp}" for imp in sibling_imports)
        if sibling_imports
        else "  (none — this section has no cross-section dependencies)"
    )

    relpath = f"{project_name}/{module_stem}.lean"
    return (
        f"You are formalising a single section of a paper into Lean 4.\n\n"
        f"Project name: {project_name}\n"
        f"Section: {section_title or '(unnamed)'}\n"
        f"Target file (relative): {relpath}\n"
        f"Root module (relative): {project_name}.lean\n\n"
        "Required sibling-section imports for this file (put them at the top,\n"
        "after any mathlib imports — they correspond to earlier sections whose\n"
        "declarations are referenced from this section):\n"
        f"{imports_block}\n\n"
        "Your task — Phase 2a (skeleton pass):\n"
        "  1. Open the target file (creating it if needed). It must contain only\n"
        "     this section's declarations, in the order I give you below.\n"
        "  2. Emit each required sibling-section import line at the top of the\n"
        "     file (after any mathlib imports). DO NOT import sections you don't\n"
        "     reference.\n"
        "  3. For every declaration: emit one typed Lean 4 statement with a\n"
        "     `sorry` body. Definitions use `def name ... := sorry` (use\n"
        "     `noncomputable def` if classical choice / `Real.*` is involved);\n"
        "     theorems/lemmas/propositions/corollaries use `theorem name : ... := by sorry`.\n"
        "  4. Above each declaration, place a `/-- ... -/` docstring carrying the\n"
        "     LaTeX body verbatim (escape `*/` if needed) so the Reviewer pass\n"
        "     can audit fidelity later.\n"
        "  5. DO NOT prove anything. Every body must be `sorry` or `by sorry`.\n"
        "     DO NOT use `axiom`. DO NOT touch other sections' files.\n"
        "  6. Validate with `lean_diagnostic_messages` until the file is\n"
        "     sorry-only (no compile errors). Use `lean_local_search`, `lean_leansearch`,\n"
        "     or `search_lean_explorer` for mathlib lookups; prefer mathlib types over\n"
        "     ad-hoc encodings.\n"
        f"  7. Ensure `import {project_name}.{module_stem}` appears in `{project_name}.lean`.\n\n"
        "Use the Lean identifier name I specify (the bold heading) for each\n"
        "declaration; do not rename. When referencing a cross-section dep, use\n"
        "the Lean name listed under that declaration. Emit declarations in the\n"
        "listed order.\n\n"
        "Declarations:\n\n" + "\n\n".join(decls)
    )

def lake_build(project_dir: Path, *, timeout: int = 600) -> tuple[bool, str]:

    try:
        proc = subprocess.run(
            ["lake", "build"],
            cwd=project_dir,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except FileNotFoundError:
        return False, "Error: `lake` not found on PATH"
    except subprocess.TimeoutExpired:
        return False, f"Error: lake build timed out after {timeout}s"
    out = (proc.stdout or "") + (proc.stderr or "")
    return proc.returncode == 0, out

async def _run_sketch_section(
    project_dir: Path,
    project_name: str,
    section_title: str,
    module_stem: str,
    states: list[FormalizationState],
    stmts: list[LatexStatement],
    model: str | None,
    *,
    sibling_imports: list[str],
    cross_section_deps_per_stmt: list[list[tuple[str, str]]],
    shared_toolsets: list | None = None,
    memory_path: Path | None = None,
) -> None:

    agent = build_sketcher(
        model=model, project_path=project_dir, shared_toolsets=shared_toolsets,
        memory_path=memory_path,
    )
    prompt = _format_section_brief(
        section_title,
        module_stem,
        project_name,
        states,
        stmts,
        sibling_imports=sibling_imports,
        cross_section_deps_per_stmt=cross_section_deps_per_stmt,
    )
    await run_agent(agent, prompt, verbose=True)

async def _run_error_fixer(
    project_dir: Path, error_log: str, model: str | None,
    shared_toolsets: list | None = None,
) -> None:
    agent = build_error_fixer(
        model=model, project_path=project_dir, shared_toolsets=shared_toolsets
    )
    prompt = (
        "The Lean project at this path failed `lake build` after the Stage 2a "
        "skeleton pass. Read the error log below, locate the offending file(s), "
        "and fix the issues. Constraints:\n"
        "  - Keep every theorem body as `by sorry` and every definition body as `sorry`.\n"
        "  - DO NOT use `axiom`.\n"
        "  - DO NOT close any proof; you are repairing signatures and imports only.\n"
        "  - When done, re-run `lean_diagnostic_messages` on touched files to confirm clean.\n\n"
        "Build output:\n```\n"
        + error_log[-8000:]
        + "\n```"
    )
    await run_agent(agent, prompt, verbose=True)

def _pin_prior_theorems(manifest: LatexManifest, state: StageState) -> None:

    for stmt in manifest.statements:
        if stmt.role != "prior" or not stmt.is_proof_target():
            continue
        st = state.by_label(stmt.name)
        if st is not None and st.status != "sorry_ok":
            st.status = "sorry_ok"

def _init_state(
    manifest: LatexManifest,
    project_dir: Path,
    manifest_path: Path,
    state_path: Path,
) -> StageState:

    if state_path.exists():
        return StageState.load(state_path)
    items = [
        FormalizationState(label=s.name, lean_name=_derive_lean_name(s))
        for s in manifest.statements
    ]
    state = StageState(
        project_dir=str(project_dir),
        manifest_path=str(manifest_path),
        items=items,
    )
    state.save(state_path)
    return state

async def stage2_assemble(
    manifest_path: str | Path,
    project_parent: str | Path,
    project_name: str | None = None,
    *,
    model: str | None = None,
    skip_proof_pass: bool = False,
    skip_skeleton_pass: bool = False,
    max_build_retries: int = 3,
    prover_max_iterations: int = 12,
) -> StageState:

    manifest_path = Path(manifest_path).resolve()
    if not manifest_path.exists():
        raise FileNotFoundError(f"manifest not found: {manifest_path}")
    manifest = LatexManifest.from_json_file(str(manifest_path))

    project_name = project_name or _lean_ident(
        manifest.title or manifest.src or "PaperFmt", fallback="PaperFmt"
    )
    project_parent = Path(project_parent).resolve()
    project_dir = project_parent / project_name

    if not project_dir.exists():
        print(f"  [2] scaffolding Lake project at {project_dir} …", file=sys.stderr)
        setup_lean_project(project_parent, project_name)

    mcp = lean_lsp_mcp_toolset(project_dir)
    shared_toolsets = [mcp, lean4_skill_toolset()]

    state_path = project_dir / ".miniformalizer" / "stage2_state.json"
    state = _init_state(manifest, project_dir, manifest_path, state_path)

    try:
        state = await _stage2_assemble_inner(
            mcp=mcp,
            shared_toolsets=shared_toolsets,
            state=state,
            state_path=state_path,
            manifest=manifest,
            project_dir=project_dir,
            project_name=project_name,
            model=model,
            skip_skeleton_pass=skip_skeleton_pass,
            skip_proof_pass=skip_proof_pass,
            max_build_retries=max_build_retries,
            prover_max_iterations=prover_max_iterations,
        )
    finally:
        await mcp.aclose()

    return state

async def _stage2_assemble_inner(
    *,
    mcp: MCPToolset,
    shared_toolsets: list,
    state: "StageState",
    state_path: "Path",
    manifest: "LatexManifest",
    project_dir: "Path",
    project_name: str,
    model: str | None,
    skip_skeleton_pass: bool,
    skip_proof_pass: bool,
    max_build_retries: int,
    prover_max_iterations: int,
) -> "StageState":

    if skip_skeleton_pass:
        if not state_path.exists():
            raise FileNotFoundError(
                f"--proof-only requires an existing stage2_state.json but none found at {state_path}"
            )
        print("  [2a] skeleton pass skipped (--proof-only)", file=sys.stderr)
        from .stage2b import stage2b_run

        _pin_prior_theorems(manifest, state)
        state.save(state_path)

        print(
            "  [2b] proof pass (LoopAgent(Sequential[Prover,Reviewer]))",
            file=sys.stderr,
        )
        await stage2b_run(
            project_dir=project_dir,
            project_name=project_name,
            manifest=manifest,
            state=state,
            model=model,
            max_iterations=prover_max_iterations,
        )
        if state_path.exists():
            state = StageState.load(state_path)
        return state

    print("  [2a] skeleton pass", file=sys.stderr)
    ordered = topological_order(manifest, include_proof_deps=False)
    initial_buckets = bucket_by_section(ordered)

    section_module: dict[str, str] = {}
    section_title_by_key: dict[str, str] = {}
    stmt_to_section: dict[int, str] = {}
    for i, (key, members) in enumerate(initial_buckets):
        title = members[0].context.section or members[0].context.chapter
        section_module[key] = _module_name(title, index=i)
        section_title_by_key[key] = title or f"Section {i + 1}"
        for stmt in members:
            stmt_to_section[stmt.index] = key

    for key, members in initial_buckets:
        module_stem = section_module[key]
        for stmt in members:
            st = state.by_label(stmt.name)
            if st is None:
                raise RuntimeError(f"missing state entry for name {stmt.name!r}")
            st.file = f"{project_name}/{module_stem}.lean"
    state.save(state_path)

    lookup = _label_to_index(manifest)
    stmts_by_index = {s.index: s for s in manifest.statements}
    section_buckets = section_topological_order(
        initial_buckets,
        stmt_to_section=stmt_to_section,
        include_proof_deps=False,
        lookup=lookup,
        stmts_by_index=stmts_by_index,
    )

    for i, (key, section_stmts) in enumerate(section_buckets):
        module_stem = section_module[key]
        section_title = section_title_by_key[key]

        cross_per_stmt: list[list[tuple[str, str]]] = []
        sibling_modules: set[str] = set()
        for stmt in section_stmts:
            cross: list[tuple[str, str]] = []
            for d in stmt.dependencies:
                if d.kind != "statement":
                    continue
                dep_idx = lookup.get(d.name)
                if dep_idx is None:
                    continue
                dep_sec = stmt_to_section.get(dep_idx)
                if dep_sec is None or dep_sec == key:
                    continue
                dep_state = state.by_label(stmts_by_index[dep_idx].name)
                if dep_state is None:
                    continue
                dep_module = f"{project_name}.{section_module[dep_sec]}"
                cross.append((dep_state.lean_name, dep_module))
                sibling_modules.add(dep_module)
            cross_per_stmt.append(cross)
        sibling_imports = sorted(f"import {m}" for m in sibling_modules)

        states = [state.by_label(s.name) for s in section_stmts]
        print(
            f"    section {i + 1}: {section_title!r} → {project_name}/{module_stem}.lean "
            f"({len(section_stmts)} stmts, imports={len(sibling_imports)})",
            file=sys.stderr,
        )
        memory_path = project_dir / ".miniformalizer" / "memory" / "sketcher" / f"{module_stem}.md"
        await _run_sketch_section(
            project_dir,
            project_name,
            section_title,
            module_stem,
            states,
            section_stmts,
            model,
            sibling_imports=sibling_imports,
            cross_section_deps_per_stmt=cross_per_stmt,
            shared_toolsets=shared_toolsets,
            memory_path=memory_path,
        )
        for st in states:
            if st is not None and st.status == "pending":
                st.status = "sketched"
        state.save(state_path)

    for attempt in range(1, max_build_retries + 2):
        print(f"  [2a] lake build (attempt {attempt}) …", file=sys.stderr)
        ok, output = lake_build(project_dir)
        if ok:
            print("  [2a] lake build OK", file=sys.stderr)
            break
        if attempt > max_build_retries:
            raise RuntimeError(
                f"Stage 2a: lake build still failing after {max_build_retries} "
                f"error_fixer retries. Tail of output:\n{output[-2000:]}"
            )
        print(
            f"  [2a] build failed — dispatching error_fixer (retry {attempt}/{max_build_retries})",
            file=sys.stderr,
        )
        await _run_error_fixer(project_dir, output, model, shared_toolsets=shared_toolsets)

    axiom_hits = _grep_axiom(project_dir / project_name)
    if axiom_hits:
        raise RuntimeError(
            "Stage 2a invariant violated: `axiom` declarations found. "
            "Aborting before 2b.\n" + "\n".join(axiom_hits)
        )

    if skip_proof_pass:
        return state

    _pin_prior_theorems(manifest, state)
    state.save(state_path)

    print(
        "  [2b] proof pass (LoopAgent(Sequential[Prover,Reviewer]))",
        file=sys.stderr,
    )
    from .stage2b import stage2b_run

    await stage2b_run(
        project_dir=project_dir,
        project_name=project_name,
        manifest=manifest,
        state=state,
        model=model,
        max_iterations=prover_max_iterations,
    )

    if state_path.exists():
        state = StageState.load(state_path)

    ok, _ = lake_build(project_dir)
    for stmt in manifest.statements:

        if stmt.role == "prior" and stmt.is_proof_target():
            continue
        st = state.by_label(stmt.name)
        if st is None or st.status == "complete":
            continue
        file_path = project_dir / st.file if st.file else None
        if (
            ok
            and file_path is not None
            and not _has_sorry_in(file_path, st.lean_name)
        ):
            st.status = "complete"
        else:
            st.status = "blocked"
    state.save(state_path)

    axiom_hits = _grep_axiom(project_dir / project_name)
    if axiom_hits:
        raise RuntimeError(
            "Stage 2b invariant violated: `axiom` declarations found.\n"
            + "\n".join(axiom_hits)
        )

    return state

def _grep_axiom(module_dir: Path) -> list[str]:

    if not module_dir.exists():
        return []
    hits: list[str] = []
    for p in module_dir.rglob("*.lean"):
        for lineno, line in enumerate(p.read_text(encoding="utf-8", errors="ignore").splitlines(), 1):
            if re.match(r"\s*axiom\b", line):
                hits.append(f"{p}:{lineno}: {line.strip()}")
    return hits

def _has_sorry_in(file_path: Path, decl_name: str) -> bool:

    if not file_path.exists():
        return True
    text = file_path.read_text(encoding="utf-8", errors="ignore")
    pattern = re.compile(
        r"^(?:noncomputable\s+)?(?:def|theorem|lemma|instance)\s+"
        + re.escape(decl_name)
        + r"\b",
        re.MULTILINE,
    )
    match = pattern.search(text)
    if not match:
        return True
    body = text[match.start():]

    end_re = re.compile(
        r"^(?:noncomputable\s+)?(?:def|theorem|lemma|instance|structure|class|inductive)\s+",
        re.MULTILINE,
    )
    after = end_re.search(body, pos=match.end() - match.start())
    chunk = body[: after.start()] if after else body
    return bool(re.search(r"\bsorry\b", chunk))

def run_stage2(
    manifest_path: str | Path,
    project_parent: str | Path,
    project_name: str | None = None,
    *,
    model: str | None = None,
    skip_proof_pass: bool = False,
    skip_skeleton_pass: bool = False,
    max_build_retries: int = 3,
    prover_max_iterations: int = 12,
) -> StageState:
    return asyncio.run(
        stage2_assemble(
            manifest_path,
            project_parent,
            project_name,
            model=model,
            skip_proof_pass=skip_proof_pass,
            skip_skeleton_pass=skip_skeleton_pass,
            max_build_retries=max_build_retries,
            prover_max_iterations=prover_max_iterations,
        )
    )
