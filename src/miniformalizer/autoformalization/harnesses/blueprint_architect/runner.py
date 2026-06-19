from __future__ import annotations

import asyncio
import inspect
import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Awaitable, Callable

from loguru import logger

from ....agent_sdk.events import Final
from ....agent_sdk.observers import maybe_create_project_mlflow_observer
from ....agent_sdk.session import Session
from ....tasks import TaskPool
from ....tools.lean_check import _format_report, _pantograph_check, _sorry_goal_states
from ...common.guidance import (
    gather_informal_guidance,
    informal_guidance_content_block,
)
from ...common.lean_checker import ServerPool, verify_source_via_pool
from ...common.lean_diagnostics import Diagnostic, Range, count_sorry, find_lake_root
from .agents import (
    build_blueprint_generator,
    build_blueprint_refiner,
    build_node_prover,
)
from .blueprint import Blueprint, Diagnosis, Node
from .project import LeanBlueprintProject
from .prompts import (
    build_annotator_prompt,
    build_generator_prompt,
    build_node_prover_prompt,
    build_refiner_prompt,
)
from .verify import (
    CEX_RE,
    DEPENDENCIES_RE,
    DIAG_CONT_RE,
    DIAG_RE,
    REASON_RE,
    DeclSpec,
    commit_bodies,
    context_parent_block,
    extract_header,
    inject_diagnosis,
    LEAN_OPTIONS,
    load_pinned_specs,
    module_decl_specs,
    node_shape_problems,
    node_sorry_free,
    normalize_prelude,
    parse_block_diagnosis,
    pinned_spec_problems,
    prelude_import_problems,
    prelude_set_option_problems,
    reconcile_elided_markers,
    reconcile_options,
    strip_managed_prelude,
    render_skeleton,
    save_pinned_specs,
    _reassemble,
    split_blocks,
    statement_prefix,
    strip_diagnosis,
    validate_node_block,
    verify_blueprint,
    VerifyResult,
)

def _make_pool_verify(
    pantograph_pool: object | None,
    *,
    project_dir: str | Path | None,
    timeout: float = 180.0,
) -> Callable[[Path], Awaitable[VerifyResult]]:


    async def verify(path: Path) -> VerifyResult:
        if pantograph_pool is not None:
            try:
                result = await verify_source_via_pool(
                    pantograph_pool, path.read_text()
                )
            except Exception as exc:
                logger.warning(
                    "warm commit verify failed ({}); falling back to lake env lean",
                    exc,
                )
                result = None
            if result is not None:
                ok, errors = result
                diags = [
                    Diagnostic(range=Range(0, 0, 0, 1), severity="error", message=e)
                    for e in errors
                ]
                return VerifyResult(ok=ok, diagnostics=diags)
        return await verify_blueprint(path, project_dir=project_dir, timeout=timeout)

    return verify

@dataclass
class NodeOutcome:
    label: str
    lean_name: str
    solved: bool
    block: str | None = None
    diagnosis: Diagnosis | None = None
    attempts: int = 0

@dataclass
class ArchitectResult:
    solved: bool
    project_dir: Path
    module_file: Path
    iterations: int
    proved_labels: list[str] = field(default_factory=list)
    unproved_labels: list[str] = field(default_factory=list)
    blueprint: Blueprint | None = None

    flagged_specs: list[str] = field(default_factory=list)

def _goal_reached(bp: Blueprint, goal: str) -> bool:

    if goal == "all":
        return bp.all_proven()
    if bp.main_label is not None and bp.by_label(bp.main_label) is None:
        return False
    main = bp.main()
    if main is None or not main.is_proven:
        return False
    reachable = bp.reachable_from_main()
    return all(n.is_proven for n in bp.nodes if n.label in reachable)

def _graph_build_failed_result(
    project: LeanBlueprintProject,
    outcome: BuildOutcome,
    *,
    iterations: int,
    blueprint: Blueprint,
) -> ArchitectResult:
    logger.error(
        "cannot continue: `lake build :blueprint` failed, so the blueprint "
        "graph is unavailable:\n{}",
        outcome.log[-4000:],
    )
    return ArchitectResult(
        solved=False,
        project_dir=project.project_dir,
        module_file=project.main_module_file,
        iterations=iterations,
        blueprint=blueprint,
    )

class AgentTransportError(Exception):


    def __init__(self, error_kind: str, text: str = ""):
        super().__init__(f"{error_kind}: {text[:200]}" if text else error_kind)
        self.error_kind = error_kind
        self.text = text

class AgentRunFailed(Exception):


    def __init__(self, problem: str):
        super().__init__(problem)
        self.problem = problem

class AgentRunStop(Exception):


    def __init__(self, payload: object = None):
        super().__init__("agent run stopped by validator")
        self.payload = payload

_TRANSPORT_KINDS = {"llm_exception", "exception", "cancelled", "no_final"}

async def _collect_final(agent, prompt: str, session: Session) -> Final:

    last: Final | None = None
    async for event in agent.run(prompt, session=session):
        if isinstance(event, Final):
            last = event
    if last is None:
        raise AgentTransportError("no_final")
    if last.is_error and (last.error_kind or "exception") in _TRANSPORT_KINDS:
        raise AgentTransportError(last.error_kind or "exception", last.text)
    return last

async def _run_agent(
    make_agent: Callable[[], object],
    prompt: str,
    make_session: Callable[[], Session],
    *,
    validate: Callable[[str], str | None]
    | Callable[[str], Awaitable[str | None]]
    | None = None,
    transport_retries: int = 2,
    format_retries: int = 2,
) -> str:

    transport_left = transport_retries
    format_left = format_retries
    agent = make_agent()
    session = make_session()
    next_prompt = prompt
    while True:
        try:
            final = await _collect_final(agent, next_prompt, session)
        except AgentTransportError as exc:
            if transport_left <= 0:
                raise
            transport_left -= 1
            delay = 2.0 * (2 ** (transport_retries - transport_left - 1))
            logger.warning(
                "agent transport failure ({}); retrying in {:.0f}s "
                "({} transport retries left)",
                exc, delay, transport_left,
            )
            await asyncio.sleep(delay)
            agent = make_agent()
            session = make_session()
            next_prompt = prompt
            continue

        cold = final.is_error
        if final.is_error:
            if final.error_kind in ("max_context", "context_overflow"):
                problem = (
                    f"Your previous run hit the context budget "
                    f"(`{final.error_kind}`) before producing an answer. Keep "
                    "the context small: make far fewer and smaller tool calls "
                    "(don't paste large modules repeatedly), and commit your "
                    "final answer much sooner."
                )
            else:
                problem = (
                    f"Your previous run ended with `{final.error_kind}` before "
                    "producing an answer. Be more economical with tool calls and "
                    "finish with your final answer."
                )
        else:
            problem = validate(final.text) if validate is not None else None
            if inspect.isawaitable(problem):
                problem = await problem
        if problem is None:
            return final.text
        if format_left <= 0:
            raise AgentRunFailed(problem)
        format_left -= 1
        logger.warning("agent output rejected ({} retries left): {}", format_left, problem)
        if cold:

            draft = _last_lean_draft(session)
            seed = (
                "\n\n### The draft you had reached (continue from THIS — do not "
                "restart):\n```lean\n" + draft + "\n```\n"
                if draft
                else ""
            )
            agent = make_agent()
            session = make_session()
            next_prompt = (
                prompt
                + "\n\n## Your previous run was unusable\n"
                + problem
                + seed
                + "\nResend your complete corrected answer."
            )
        else:

            next_prompt = (
                "## Your previous answer didn't pass validation\n"
                + problem
                + "\nFix exactly these issues and resend your complete corrected "
                "answer (the whole module in one ```lean block)."
            )

def _module_format_problem(text: str) -> str | None:

    code = _extract_lean(text)
    if not code.strip():
        return (
            "No Lean code found. End your reply with the complete module in "
            "one ```lean fenced block."
        )
    _, blocks, _ = split_blocks(code)
    if not blocks:
        return (
            "Your module contains no `@[blueprint ...]` declaration blocks. "
            "Every node must be a declaration tagged with `@[blueprint ...]`."
        )
    return None

_FENCE_RE = re.compile(r"```(?:lean)?\s*\n(.*?)```", re.DOTALL)

def _extract_lean(text: str) -> str:

    matches = _FENCE_RE.findall(text or "")
    if matches:
        return matches[-1].strip()
    stripped = (text or "").strip()
    if stripped.startswith("```"):
        stripped = re.sub(r"^```(?:lean)?\s*\n?|```\s*$", "", stripped).strip()
    return stripped

def _last_lean_draft(session: Session) -> str | None:

    for msg in reversed(getattr(session, "messages", []) or []):
        if msg.get("role") != "assistant":
            continue
        content = msg.get("content")
        if isinstance(content, str) and _FENCE_RE.search(content):
            return _FENCE_RE.findall(content)[-1].strip()
    return None

_ARCHITECT_IMPORT_RE = re.compile(r"(?m)^\s*import\s+Architect\b")

def _ensure_architect_import(module: str) -> str:

    if _ARCHITECT_IMPORT_RE.search(module):
        return module
    lines = module.splitlines()
    insert_at = 0
    if lines and lines[0].strip() == "module":
        insert_at = 1
        if len(lines) > 1 and lines[1].strip() == "":
            insert_at = 2
    while insert_at < len(lines) and lines[insert_at].startswith("import "):
        insert_at += 1
    lines.insert(insert_at, "import Architect")
    return "\n".join(lines) + ("\n" if module.endswith("\n") or not module else "")

def _parse_diagnosis_header(block: str) -> tuple[Diagnosis | None, str]:

    lines = block.splitlines()
    diag_status: str | None = None
    reason = ""
    lemmas: list[str] = []
    cex = ""
    consumed = 0
    acc_field: str | None = None
    for ln in lines:
        if (m := DIAG_RE.match(ln)) is not None:
            diag_status = m.group(1)
            acc_field = None
        elif (m := REASON_RE.match(ln)) is not None:
            reason = m.group(1).strip()
            acc_field = "reason"
        elif (m := DEPENDENCIES_RE.match(ln)) is not None:
            lemmas = [s.strip() for s in m.group(1).split(",") if s.strip()]
            acc_field = None
        elif (m := CEX_RE.match(ln)) is not None:
            cex = m.group(1).strip()
            acc_field = "cex"
        elif (m := DIAG_CONT_RE.match(ln)) is not None:
            cont = m.group(1).strip()
            if acc_field == "reason":
                reason += "\n" + cont
            elif acc_field == "cex":
                cex += "\n" + cont
        elif ln.strip() == "" and diag_status is not None:
            pass
        else:
            break
        consumed += 1
    if diag_status is None:
        return None, block
    status = "statement_wrong" if "wrong" in diag_status.lower() else "proof_too_hard"
    diag = Diagnosis(
        status=status,
        reason=reason,
        suggested_lemmas=lemmas,
        counterexample=cex,
    )
    return diag, "\n".join(lines[consumed:]).strip()

def _block_for(text: str, lean_name: str) -> str | None:

    _, blocks, _ = split_blocks(text)
    if lean_name in blocks:
        return blocks[lean_name]
    short = lean_name.rsplit(".", 1)[-1]
    cands = [b for n, b in blocks.items() if n.rsplit(".", 1)[-1] == short]
    return cands[0] if len(cands) == 1 else None

def _rel_to_project(path: Path, project_dir: Path) -> str:
    try:
        return str(path.resolve().relative_to(project_dir.resolve()))
    except ValueError:
        return path.name

def _parent_lean_names(bp: Blueprint, node: Node) -> list[str]:

    names: list[str] = []
    seen: set[str] = set()
    for dep_label in node.deps:
        parent = bp.by_label(dep_label)
        for name in parent.lean_names if parent is not None else [dep_label]:
            if name not in seen:
                names.append(name)
                seen.add(name)
    return names

def _restricted_context(
    bp: Blueprint, node: Node, lean_name: str, canonical_text: str
) -> tuple[str, list[str], list[str], str]:

    prelude, blocks, order = split_blocks(canonical_text)
    direct_names = _parent_lean_names(bp, node)
    closure_labels = bp.deps_closure(node.label)
    context_names = set(direct_names)
    for dep_label in closure_labels:
        parent = bp.by_label(dep_label)
        for name in parent.lean_names if parent is not None else [dep_label]:
            context_names.add(name)
    context_blocks = [
        context_parent_block(blocks[n])
        for n in _topo_name_order(bp, order)
        if n in context_names and n in blocks
    ]
    node_block = blocks.get(lean_name) or _block_for(canonical_text, lean_name) or ""
    return prelude, context_blocks, direct_names, node_block

def _topo_name_order(bp: Blueprint, file_order: list[str]) -> list[str]:

    topo = bp.topo_order()
    if topo is None:
        return file_order
    names: list[str] = []
    seen: set[str] = set()
    for label in topo:
        node = bp.by_label(label)
        for name in node.lean_names if node is not None else [label]:
            if name not in seen:
                names.append(name)
                seen.add(name)
    for name in file_order:
        if name not in seen:
            names.append(name)
            seen.add(name)
    return names

_USES_SORRY_RE = re.compile(r"declaration uses ['`]sorry['`]")

async def _check_via_pool(
    pool: object | None,
    code: str,
    *,
    project_dir: Path,
    node_block: str | None = None,
) -> tuple[bool, str]:

    scoped = node_block is not None
    sorry_n = count_sorry(node_block if scoped else code)
    if pool is None:
        return False, "no Pantograph pool available for verification"
    async with pool.lease() as server:
        if server is None:
            return False, "Pantograph server unavailable for verification"
        ok, diags, error_goals = await _pantograph_check(code, server)
        sorry_goals = await _sorry_goal_states(code, server) if sorry_n > 0 else []
    if scoped:
        diags = [d for d in diags if not _USES_SORRY_RE.search(d.message)]
    report = _format_report(
        backend="pantograph",
        ok=ok,
        diags=diags,
        sorry_count=sorry_n,
        error_goals=error_goals,
        sorry_goals=sorry_goals,
    )
    return ok, report

async def _prove_one_node(
    node: Node,
    *,
    bp: Blueprint,
    project: LeanBlueprintProject,
    canonical_text: str,
    model: str | None,
    retries: int,
    observer,
    pantograph_pool: object | None = None,
    run_options: str = LEAN_OPTIONS,
    run_header: str | None = None,
) -> NodeOutcome:

    lean_name = node.lean_names[0] if node.lean_names else node.label
    prelude, parent_blocks, direct_names, node_block = _restricted_context(
        bp, node, lean_name, canonical_text
    )

    prover = build_node_prover(
        module_file=project.main_module_file,
        project_dir=project.project_dir,
        model=model,
        name=f"NodeProver[{node.label}]",
        pantograph_pool=pantograph_pool,
        node_lean_name=lean_name,
        canonical_block=node_block,
    )
    if observer is not None:
        prover.observer = observer

    def make_session() -> Session:
        sess = Session()
        sess.state["session_id"] = f"{node.label}"
        sess.state["_mlflow_new_trace"] = True
        sess.state["project_dir"] = str(project.project_dir)
        sess.state["target_file"] = str(project.main_module_file)
        if pantograph_pool is not None:
            sess.state["_pantograph_pool"] = pantograph_pool

        sess.state["_blueprint_options"] = run_options
        if run_header is not None:
            sess.state["_blueprint_header"] = run_header
        return sess

    prompt = build_node_prover_prompt(
        node_label=node.label,
        node_lean_name=lean_name,
        statement_text=node.statement_text,
        proof_text=node.proof_text,
        prelude=prelude,
        parent_blocks=parent_blocks,
        direct_names=direct_names,
        node_block=node_block,
    )

    holder: dict = {}

    async def validate(text: str) -> str | None:
        holder["attempts"] = holder.get("attempts", 0) + 1
        diag, block = _parse_diagnosis_header(_extract_lean(text))
        if diag is not None:

            raise AgentRunStop(diag)

        block = strip_diagnosis(block).strip() if block else block
        if not block:
            holder["reason"] = "no output"
            return "Your last message contained no Lean block."
        problem = validate_node_block(block, node_block, lean_name)
        if problem is not None:
            holder["reason"] = problem
            return problem
        candidate = (
            prelude.rstrip()
            + "\n\n"
            + "\n\n".join(b.strip() for b in parent_blocks)
            + ("\n\n" if parent_blocks else "")
            + block.strip()
            + "\n"
        )
        ok, report = await _check_via_pool(
            pantograph_pool, candidate, project_dir=project.project_dir,
            node_block=block,
        )
        if ok and node_sorry_free(block):
            holder["block"] = block
            return None
        reason = report
        if ok and not node_sorry_free(block):

            reason = (report + "\n\n" if report.strip() else "") + (
                "Your proof still contains `sorry`/`sorry_using` — it must be a "
                "complete, sorry-free proof of the node."
            )
        holder["reason"] = reason
        return reason

    attempts = lambda: max(holder.get("attempts", 0), 1)
    try:
        await _run_agent(
            lambda: prover, prompt, make_session,
            validate=validate, format_retries=max(retries - 1, 0),
        )
    except AgentRunStop as stop:
        return NodeOutcome(
            node.label, lean_name, False, diagnosis=stop.payload, attempts=attempts()
        )
    except AgentTransportError as exc:

        logger.warning("node {}: transport failure: {}", node.label, exc)
        return NodeOutcome(node.label, lean_name, False, attempts=attempts())
    except AgentRunFailed:
        return NodeOutcome(
            node.label, lean_name, False,
            diagnosis=Diagnosis(
                status="proof_too_hard",
                reason=holder.get("reason", "exhausted retries"),
            ),
            attempts=retries,
        )
    return NodeOutcome(
        node.label, lean_name, True, block=holder["block"], attempts=attempts()
    )

async def prove_all_nodes(
    project: LeanBlueprintProject,
    bp: Blueprint,
    *,
    model: str | None = None,
    concurrency: int = 8,
    node_retries: int = 6,
    observer=None,
    pantograph_pool: object | None = None,
    run_options: str = LEAN_OPTIONS,
    run_header: str | None = None,
) -> dict[str, NodeOutcome]:

    targets = [n for n in bp.unproven() if n.lean_names]
    if not targets:
        return {}

    canonical_text = project.main_module_file.read_text()

    conc = max(1, min(concurrency, len(targets)))
    task_pool = TaskPool(max_concurrent=conc)
    for n in targets:
        task_pool.submit(
            _prove_one_node, n,
            bp=bp, project=project, canonical_text=canonical_text, model=model,
            retries=node_retries, observer=observer, pantograph_pool=pantograph_pool,
            run_options=run_options, run_header=run_header,
            name=n.label,
        )
    named_results = await task_pool.wait_for_all()
    outcomes: dict[str, NodeOutcome] = {}
    proved: dict[str, str] = {}
    by_label = {name: result for name, result in named_results}
    for n in targets:
        r = by_label.get(n.label)
        if r is None:
            outcomes[n.label] = NodeOutcome(
                n.label, n.lean_names[0], False,
                diagnosis=Diagnosis(status="proof_too_hard", reason="task missing"),
            )
            continue
        if isinstance(r, BaseException):
            outcomes[n.label] = NodeOutcome(
                n.label, n.lean_names[0], False,
                diagnosis=Diagnosis(status="proof_too_hard", reason=f"error: {r}"),
            )
            continue
        outcomes[n.label] = r
        if r.solved and r.block is not None:
            proved[r.lean_name] = r.block

    if proved:
        commit = await commit_bodies(
            project.main_module_file, proved, project_dir=project.project_dir,
            verify=_make_pool_verify(
                pantograph_pool, project_dir=project.project_dir
            ),
        )
        logger.info(
            "commit: {} accepted, {} reverted (final_ok={})",
            len(commit.committed), len(commit.rejected), commit.final_ok,
        )
        committed = set(commit.committed)

        for label, oc in outcomes.items():
            if oc.solved and oc.lean_name not in committed:
                oc.solved = False
                oc.diagnosis = Diagnosis(
                    status="proof_too_hard",
                    reason="proof did not survive commit (regressed the module)",
                )
    return outcomes

def _record_diagnoses(
    module_file: Path,
    bp: Blueprint,
    outcomes: dict[str, NodeOutcome],
    pinned: list[DeclSpec] | None = None,
) -> None:

    pinned_sigs = {s.signature for s in (pinned or []) if s.kind == "theorem"}
    text = module_file.read_text()
    prelude, blocks, order = split_blocks(text)
    changed = False
    for label, oc in outcomes.items():
        if oc.solved or oc.diagnosis is None:
            continue
        node = bp.by_label(label)
        names = list(node.lean_names) if node and node.lean_names else []
        for name in [*names, oc.lean_name]:
            if name in blocks:
                if (
                    oc.diagnosis.status == "statement_wrong"
                    and statement_prefix(blocks[name]) in pinned_sigs
                ):
                    logger.error(
                        "pinned spec `{}` diagnosed statement_wrong: {} {}",
                        name,
                        oc.diagnosis.reason,
                        f"(counterexample: {oc.diagnosis.counterexample})"
                        if oc.diagnosis.counterexample else "",
                    )
                _, prev_attempts = parse_block_diagnosis(blocks[name])
                blocks[name] = inject_diagnosis(
                    blocks[name], oc.diagnosis, prev_attempts + max(1, oc.attempts)
                )
                changed = True
                break
    if changed:
        module_file.write_text(_reassemble(prelude, blocks, order))

def _flagged_specs(module_text: str, pinned: list[DeclSpec] | None) -> list[str]:

    pinned_sigs = {s.signature for s in (pinned or []) if s.kind == "theorem"}
    if not pinned_sigs:
        return []
    _, blocks, order = split_blocks(module_text)
    flagged: list[str] = []
    for name in order:
        d, _ = parse_block_diagnosis(blocks[name])
        if (
            d is not None
            and d.status == "statement_wrong"
            and statement_prefix(blocks[name]) in pinned_sigs
        ):
            flagged.append(name)
    return flagged

def _format_diagnostics(bp: Blueprint, module_text: str) -> str:

    _, blocks, _ = split_blocks(module_text)
    lines: list[str] = []
    for n in bp.unproven():
        for name in n.lean_names:
            block = blocks.get(name)
            if block is None:
                continue
            d, attempts = parse_block_diagnosis(block)
            if d is None:
                break
            sig = f" ({name})"
            helpers = (
                " | suggested: " + ", ".join(d.suggested_lemmas)
                if d.suggested_lemmas else ""
            )
            cex = f" | counterexample: {d.counterexample}" if d.counterexample else ""
            tries = f" | attempts: {attempts}" if attempts else ""
            lines.append(
                f"- `{n.label}`{sig} — {d.status}: {d.reason}{helpers}{cex}{tries}"
            )
            break
    return "\n".join(lines) if lines else "(no diagnostics)"

def _structure_problems(
    bp: Blueprint, main_label: str | None, goal: str = "main"
) -> list[str]:

    problems = []
    for p in bp.validate_structure():
        if p.startswith("nodes unreachable from main"):
            if goal != "all":
                logger.warning("blueprint has {}", p)
        else:
            problems.append(p)
    if main_label is not None and bp.by_label(main_label) is None:
        problems.append(f"no node carries the main label `{main_label}`")
    return problems

async def _generate_blueprint(
    project: LeanBlueprintProject,
    *,
    statement: str,
    nl_proof: str | None,
    module_path: str,
    make_generator,
    make_session: Callable[[], Session],
    main_label: str | None,
    goal: str = "main",
    pinned: list[DeclSpec] | None = None,
    annotate: bool = False,
    generation_retries: int = 4,
    options: str = LEAN_OPTIONS,
    header: str | None = None,
    guidance: str | None = None,
) -> Blueprint | None:

    module_file = project.main_module_file
    original = module_file.read_text() if module_file.exists() else ""
    pinned = pinned if pinned is not None else module_decl_specs(statement or "")

    managed = f"{header}\n\n{options}" if header else options
    base_prompt = (
        build_annotator_prompt(statement, nl_proof, module_path, managed)
        if annotate
        else build_generator_prompt(
            statement, nl_proof, module_path, managed, guidance=guidance
        )
    )

    holder: dict[str, Blueprint] = {}

    async def _validate_and_commit(text: str) -> str | None:

        fmt = _module_format_problem(text)
        if fmt is not None:
            return fmt
        raw = _ensure_architect_import(_extract_lean(text))
        problems = prelude_set_option_problems(raw, options)
        if header:
            problems.extend(prelude_import_problems(raw, header))
        module = normalize_prelude(raw, options, header=header)
        problems.extend(node_shape_problems(module))
        problems.extend(pinned_spec_problems(pinned, module))
        if problems:
            return "\n".join(f"- {p}" for p in problems)
        module_file.write_text(module + ("\n" if not module.endswith("\n") else ""))
        bp, outcome = await project.graph(main_label=main_label)
        if not outcome.ok:
            module_file.write_text(original)
            return "`lake build :blueprint` failed on your module:\n" + outcome.log[-2000:]
        sprobs = _structure_problems(bp, main_label, goal)
        if sprobs:
            module_file.write_text(original)
            return "\n".join(f"- {p}" for p in sprobs)
        holder["bp"] = bp
        return None

    try:
        await _run_agent(
            make_generator, base_prompt, make_session,
            validate=_validate_and_commit, format_retries=generation_retries,
        )
    except (AgentTransportError, AgentRunFailed) as exc:
        logger.error("generator produced no usable module: {}", exc)
        if module_file.exists() or original:
            module_file.write_text(original)
        return None
    return holder.get("bp")

def _make_refiner_validate(
    skeleton: str,
    bp: Blueprint,
    proved: dict[str, str],
    *,
    pinned: list[DeclSpec] | None = None,
    goal: str = "main",
    options: str = LEAN_OPTIONS,
    header: str | None = None,
) -> Callable[[str], str | None]:

    _, old_blocks, _ = split_blocks(skeleton)
    main = bp.main()
    main_name = main.lean_names[0] if main is not None and main.lean_names else None
    pinned = pinned or []

    def validate(text: str) -> str | None:
        problem = _module_format_problem(text)
        if problem is not None:
            return problem
        module = _extract_lean(text)
        _, new_blocks, _ = split_blocks(module)
        problems: list[str] = []
        changed = {
            name: block
            for name, block in new_blocks.items()
            if old_blocks.get(name, "").strip() != block.strip()
        }
        if changed:
            problems.extend(
                node_shape_problems("".join(changed.values()))
            )
        problems.extend(prelude_set_option_problems(module, options))
        if header:
            problems.extend(prelude_import_problems(module, header))
        problems.extend(pinned_spec_problems(pinned, module))
        if goal == "main" and main_name is not None:
            if main_name not in new_blocks:
                problems.append(
                    f"you removed the target node `{main_name}` — the graph "
                    "must stay rooted at it"
                )
            elif main_name in old_blocks and statement_prefix(
                new_blocks[main_name]
            ) != statement_prefix(old_blocks[main_name]):
                problems.append(
                    f"you changed the target `{main_name}`'s statement — "
                    "keep it verbatim"
                )
        for name, full_block in proved.items():
            if name in new_blocks and statement_prefix(
                new_blocks[name]
            ) != statement_prefix(full_block):
                problems.append(
                    f"`{name}` is already proved — keep its signature "
                    "verbatim (or drop the node entirely), never restate it"
                )
        if problems:
            return "\n".join(f"- {p}" for p in problems)
        return None

    return validate

def _proved_blocks(bp: Blueprint, module_text: str) -> dict[str, str]:

    _, blocks, _ = split_blocks(module_text)
    proved: dict[str, str] = {}
    for n in bp.nodes:
        if not n.is_proven:
            continue
        for name in n.lean_names:
            if name in blocks:
                proved[name] = blocks[name]
    return proved

async def run_architect(
    statement: str,
    *,
    project_dir: str | Path,
    module_file: str | Path,
    nl_proof: str | None = None,
    main_label: str | None = None,
    max_iterations: int = 3,
    node_concurrency: int = 8,
    node_retries: int = 6,
    pool_size: int | None = None,
    model: str | None = None,
    skip_generation: bool = False,
    annotate: bool = False,
    goal: str = "main",
    use_guidance: bool = True,
    observer=None,
) -> ArchitectResult:

    project = LeanBlueprintProject.at(project_dir, module_file)
    if observer is None:

        experiment_name = (
            f"blueprint_architect/{project.main_module_file.stem}"
        )
        if main_label:
            experiment_name += f"/{main_label}"
        observer = maybe_create_project_mlflow_observer(
            project.project_dir,
            experiment_name=experiment_name,
        )
    if project.prepare():
        await project.lake_update()

    original_source = project.main_module_file.read_text()

    run_header = extract_header(original_source)
    run_options = reconcile_options(original_source)

    project.main_module_file.write_text(
        normalize_prelude(original_source, run_options, header=run_header)
    )
    effective_pool_size = pool_size if pool_size is not None else 1
    pantograph_pool = ServerPool.for_source(
        project.project_dir,
        original_source,
        max_size=max(1, effective_pool_size),

        server_timeout=300,
    )
    try:
        return await _run_architect_loop(
            statement,
            project=project,
            nl_proof=nl_proof,
            main_label=main_label,
            max_iterations=max_iterations,
            node_concurrency=node_concurrency,
            node_retries=node_retries,
            model=model,
            skip_generation=skip_generation,
            annotate=annotate,
            goal=goal,
            use_guidance=use_guidance,
            observer=observer,
            pantograph_pool=pantograph_pool,
            run_options=run_options,
            run_header=run_header,
        )
    finally:
        await pantograph_pool.close_all()

async def _run_architect_loop(
    statement: str,
    *,
    project: LeanBlueprintProject,
    nl_proof: str | None,
    main_label: str | None,
    max_iterations: int,
    node_concurrency: int,
    node_retries: int,
    model: str | None,
    skip_generation: bool,
    observer,
    pantograph_pool: object,
    annotate: bool = False,
    goal: str = "main",
    use_guidance: bool = True,
    run_options: str = LEAN_OPTIONS,
    run_header: str | None = None,
) -> ArchitectResult:
    module_path = _rel_to_project(project.main_module_file, project.project_dir)

    pinned_sidecar = project.main_module_file.with_suffix(".pinned.json")
    if not skip_generation:
        pinned = module_decl_specs(statement)

        try:
            save_pinned_specs(pinned_sidecar, pinned)
        except OSError as exc:
            logger.warning(
                "could not persist pinned specs to {} ({}); resumes of this "
                "workspace will not be able to re-protect the target",
                pinned_sidecar.name, exc,
            )
    else:
        pinned = load_pinned_specs(pinned_sidecar)
        if pinned:
            logger.info(
                "resume: restored {} pinned spec(s) from {} — the target/spec "
                "declarations stay protected this run",
                len(pinned), pinned_sidecar.name,
            )
        else:
            logger.warning(
                "resume with no persisted pinned specs ({}): spec/target "
                "declarations are UNPROTECTED this run (pre-persistence "
                "workspace) — the refiner may drop the target theorem. Regenerate "
                "from the plain statement to re-establish the pin.",
                pinned_sidecar.name,
            )

    def make_agent_session(session_id: str) -> Callable[[], Session]:
        def make() -> Session:
            sess = Session()
            sess.state["session_id"] = session_id
            sess.state["project_dir"] = str(project.project_dir)
            sess.state["target_file"] = str(project.main_module_file)
            sess.state["_pantograph_pool"] = pantograph_pool
            sess.state["_blueprint_options"] = run_options
            if run_header is not None:
                sess.state["_blueprint_header"] = run_header
            return sess

        return make

    if main_label is None and goal == "main":
        logger.warning(
            "no --main-label given: the *last* node in the module is treated "
            "as the target, which is order-dependent — pass a main label "
            "(or use goal='all')."
        )

    guidance: str | None = None
    if use_guidance:
        files = gather_informal_guidance(project.project_dir)
        guidance = informal_guidance_content_block(files) or None
        if guidance:
            logger.info(
                "blueprint architect: inlining {} informal-guidance file(s) "
                "from {}/ into generator + refiner prompts",
                len(files), "informal_guidance",
            )

    if not skip_generation:
        def make_generator():
            gen = build_blueprint_generator(
                model,
                project_path=project.project_dir,
                target_file=project.main_module_file,
                pantograph_pool=pantograph_pool,
                annotate=annotate,
                pinned=pinned,
            )
            if observer is not None:
                gen.observer = observer
            return gen

        bp = await _generate_blueprint(
            project,
            statement=statement,
            nl_proof=nl_proof,
            module_path=module_path,
            make_generator=make_generator,
            make_session=make_agent_session("blueprint-generator"),
            main_label=main_label,
            goal=goal,
            pinned=pinned,
            annotate=annotate,
            options=run_options,
            header=run_header,
            guidance=guidance,
        )
        if bp is None:
            logger.error(
                "generation failed all gates — aborting instead of looping on "
                "an invalid blueprint"
            )
            return ArchitectResult(
                solved=False,
                project_dir=project.project_dir,
                module_file=project.main_module_file,
                iterations=0,
            )
    else:
        bp, outcome = await project.graph(main_label=main_label)
        if not outcome.ok:
            return _graph_build_failed_result(
                project, outcome, iterations=0, blueprint=bp
            )
    logger.info("initial graph: {} nodes ({} unproved)", len(bp.nodes), len(bp.unproven()))

    iterations = 0
    for k in range(max_iterations):
        iterations = k + 1
        outcomes = await prove_all_nodes(
            project, bp,
            model=model, concurrency=node_concurrency,
            node_retries=node_retries, observer=observer,
            pantograph_pool=pantograph_pool,
            run_options=run_options,
            run_header=run_header,
        )
        bp, outcome = await project.graph(main_label=main_label)
        if not outcome.ok:
            return _graph_build_failed_result(
                project, outcome, iterations=iterations, blueprint=bp
            )

        if _goal_reached(bp, goal):
            main = bp.main()
            done = main.label if goal == "main" and main is not None else "all nodes"
            logger.info("goal `{}` reached at iteration {}", done, iterations)
            await project.build_blueprint_export()
            return ArchitectResult(
                solved=True, project_dir=project.project_dir,
                module_file=project.main_module_file, iterations=iterations,
                proved_labels=[n.label for n in bp.nodes if n.is_proven],
                unproved_labels=[n.label for n in bp.unproven()],
                blueprint=bp,
            )

        _record_diagnoses(project.main_module_file, bp, outcomes, pinned)

        pre_refine_text = project.main_module_file.read_text()
        diag_block = _format_diagnostics(bp, pre_refine_text)
        proved = _proved_blocks(bp, pre_refine_text)

        skeleton = strip_managed_prelude(render_skeleton(pre_refine_text, bp))
        refiner_validate = _make_refiner_validate(
            skeleton,
            bp,
            proved,
            pinned=pinned,
            goal=goal,
            options=run_options,
            header=run_header,
        )

        def make_refiner():
            refiner = build_blueprint_refiner(
                model,
                project_path=project.project_dir,
                target_file=project.main_module_file,
                pantograph_pool=pantograph_pool,
                pinned=pinned,
            )
            if observer is not None:
                refiner.observer = observer
            return refiner

        refined_ok = False
        try:
            final = await _run_agent(
                make_refiner,
                build_refiner_prompt(
                    module_path, skeleton, diag_block, guidance=guidance
                ),
                make_agent_session(f"blueprint-refiner-{iterations}"),
                validate=refiner_validate,

                format_retries=6,
            )
        except (AgentTransportError, AgentRunFailed) as exc:
            logger.error(
                "refiner produced no usable module ({}); skipping refinement "
                "for iteration {}",
                exc, iterations,
            )
        else:
            module = normalize_prelude(
                _ensure_architect_import(_extract_lean(final)),
                run_options,
                header=run_header,
            )
            project.main_module_file.write_text(module + ("\n" if not module.endswith("\n") else ""))
            if proved:

                repin = await commit_bodies(
                    project.main_module_file, proved, project_dir=project.project_dir,
                    verify=_make_pool_verify(
                        pantograph_pool, project_dir=project.project_dir
                    ),
                )
                logger.info(
                    "proof re-attach: {} blocks landed, {} stayed elided (ok={})",
                    len(repin.committed), len(repin.rejected), repin.final_ok,
                )
                if repin.rejected:

                    project.main_module_file.write_text(
                        reconcile_elided_markers(
                            project.main_module_file.read_text()
                        )
                    )
            bp, outcome = await project.graph(main_label=main_label)
            problems = (
                _structure_problems(bp, main_label, goal)
                if outcome.ok
                else ["`lake build :blueprint` failed:\n" + outcome.log[-1000:]]
            )
            if problems:
                logger.warning(
                    "refined module rejected after merge ({}); restoring the "
                    "previous module",
                    "; ".join(problems),
                )
                project.main_module_file.write_text(pre_refine_text)
            else:
                refined_ok = True
        if not refined_ok:
            bp, outcome = await project.graph(main_label=main_label)
            if not outcome.ok:
                return _graph_build_failed_result(
                    project, outcome, iterations=iterations, blueprint=bp
                )

    await project.build_blueprint_export()
    return ArchitectResult(
        solved=_goal_reached(bp, goal),
        project_dir=project.project_dir,
        module_file=project.main_module_file,
        iterations=iterations,
        proved_labels=[n.label for n in bp.nodes if n.is_proven],
        unproved_labels=[n.label for n in bp.unproven()],
        blueprint=bp,
        flagged_specs=_flagged_specs(project.main_module_file.read_text(), pinned),
    )

def _has_blueprint_nodes(text: str) -> bool:

    return "@[blueprint" in text or "@[ blueprint" in text

async def run_blueprint_in_dir(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    main_label: str | None = None,
    nl_proof: str | None = None,
    model: str | None = None,
    max_iterations: int = 3,
    node_concurrency: int = 8,
    node_retries: int = 6,
    pool_size: int | None = None,
    goal: str | None = None,
    use_guidance: bool = True,
    observer=None,
) -> ArchitectResult:

    proj = Path(project_dir).resolve()
    if not proj.exists():
        raise FileNotFoundError(f"project directory not found: {proj}")
    if not ((proj / "lakefile.toml").exists() or (proj / "lakefile.lean").exists()):
        raise FileNotFoundError(f"not a Lake project (no lakefile): {proj}")

    target = Path(target_file)
    target = target if target.is_absolute() else (proj / target)
    target = target.resolve()
    if target.suffix != ".lean":
        raise ValueError(f"target is not a .lean file: {target}")

    text = target.read_text() if target.exists() else ""
    skip_generation = bool(text) and _has_blueprint_nodes(text)
    statement = "" if skip_generation else text

    annotate = False
    if goal is None:

        goal = "main" if main_label is not None else "all"

    return await run_architect(
        statement,
        project_dir=proj,
        module_file=target,
        nl_proof=nl_proof,
        main_label=main_label,
        max_iterations=max_iterations,
        node_concurrency=node_concurrency,
        node_retries=node_retries,
        pool_size=pool_size,
        model=model,
        skip_generation=skip_generation,
        annotate=annotate,
        goal=goal,
        use_guidance=use_guidance,
        observer=observer,
    )

async def run_blueprint_on_file(
    target_file: str | Path,
    *,
    project_dir: str | Path | None = None,
    main_label: str | None = None,
    nl_proof: str | None = None,
    model: str | None = None,
    max_iterations: int = 3,
    node_concurrency: int = 4,
    node_retries: int = 6,
    pool_size: int | None = None,
    goal: str | None = None,
    use_guidance: bool = True,
    observer=None,
) -> ArchitectResult:

    root = Path(project_dir).resolve() if project_dir is not None else find_lake_root(target_file)
    return await run_blueprint_in_dir(
        root,
        target_file=Path(target_file).resolve(),
        main_label=main_label,
        nl_proof=nl_proof,
        model=model,
        max_iterations=max_iterations,
        node_concurrency=node_concurrency,
        node_retries=node_retries,
        pool_size=pool_size,
        goal=goal,
        use_guidance=use_guidance,
        observer=observer,
    )
