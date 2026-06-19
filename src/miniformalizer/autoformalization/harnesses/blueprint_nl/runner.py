from __future__ import annotations

import asyncio
import shutil
import uuid
from dataclasses import dataclass, field
from pathlib import Path

from loguru import logger

from ....agent_sdk.observers import maybe_create_project_mlflow_observer
from ....agent_sdk.session import Session
from ....tasks import TaskPool
from ...common.lean_diagnostics import find_lake_root
from ..blueprint_architect.blueprint import Diagnosis
from ..blueprint_architect.verify import node_sorry_free, verify_blueprint
from .agents import build_blueprint_nl_generator, build_blueprint_nl_node_prover, build_blueprint_nl_refiner
from .graph import (
    Node,
    commit_comment_bodies,
    goal_node,
    parse_nodes,
    split_comment_blocks,
)
from .prompts import (
    build_blueprint_nl_generator_prompt,
    build_blueprint_nl_node_prover_prompt,
    build_blueprint_nl_refiner_prompt,
)

@dataclass
class NodeOutcome:
    label: str
    lean_name: str
    solved: bool
    block: str | None = None
    diagnosis: Diagnosis | None = None
    attempts: int = 0

@dataclass
class BlueprintNLResult:
    solved: bool
    project_dir: Path
    target_file: Path
    iterations: int
    proved_labels: list[str] = field(default_factory=list)
    unproved_labels: list[str] = field(default_factory=list)

async def _drain(agent, prompt: str, session: Session) -> None:
    async for _ in agent.run(prompt, session=session):
        pass

def _block_for(text: str, lean_name: str) -> str | None:

    _, blocks, _ = split_comment_blocks(text)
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

def _parent_lean_names(nodes: list[Node], node: Node) -> list[str]:

    by_label = {n.label: n for n in nodes}
    names: list[str] = []
    seen: set[str] = set()
    for dep in node.deps:
        parent = by_label.get(dep)
        name = parent.lean_name if parent is not None else dep
        if name not in seen:
            names.append(name)
            seen.add(name)
    return names

async def _prove_one_node(
    node: Node,
    *,
    nodes: list[Node],
    target_file: Path,
    project_dir: Path,
    work_root: Path,
    model: str | None,
    retries: int,
    observer,
) -> NodeOutcome:
    work_dir = work_root / node.label.replace(":", "_").replace("/", "_")
    work_dir.mkdir(parents=True, exist_ok=True)
    copy = work_dir / target_file.name
    shutil.copy2(target_file, copy)

    prover = build_blueprint_nl_node_prover(
        work_dir=work_dir,
        module_file=copy,
        project_dir=project_dir,
        model=model,
        name=f"BlueprintNLNodeProver[{node.label}]",
    )
    if observer is not None:
        prover.observer = observer

    feedback = ""
    for attempt in range(1, retries + 1):
        prompt = build_blueprint_nl_node_prover_prompt(
            node_label=node.label,
            node_lean_name=node.lean_name,
            sketch=node.sketch,
            parent_lean_names=_parent_lean_names(nodes, node),
            module_file=copy.name,
            feedback=feedback,
        )
        sess = Session()
        sess.state["session_id"] = f"{work_root.name}-{node.label}"
        sess.state["_mlflow_new_trace"] = True
        await _drain(prover, prompt, sess)

        text = copy.read_text()
        block = _block_for(text, node.lean_name)
        res = await verify_blueprint(copy, project_dir=project_dir)
        solved = res.ok and block is not None and node_sorry_free(block)
        if solved:
            return NodeOutcome(node.label, node.lean_name, True, block=block, attempts=attempt)

        diag_d = sess.state.get("_architect_diagnosis")
        if diag_d is not None:
            return NodeOutcome(
                node.label, node.lean_name, False,
                diagnosis=Diagnosis.from_dict(diag_d), attempts=attempt,
            )
        feedback = res.summary()

    return NodeOutcome(
        node.label, node.lean_name, False,
        diagnosis=Diagnosis(status="proof_too_hard", reason="exhausted retries"),
        attempts=retries,
    )

async def _prove_all_nodes(
    nodes: list[Node],
    *,
    target_file: Path,
    project_dir: Path,
    model: str | None,
    concurrency: int,
    node_retries: int,
    observer,
) -> dict[str, NodeOutcome]:

    targets = [n for n in nodes if not node_sorry_free(n.block)]
    if not targets:
        return {}
    work_root = project_dir / ".lake" / "blueprint-nl-work" / uuid.uuid4().hex[:8]
    work_root.mkdir(parents=True, exist_ok=True)

    conc = max(1, min(concurrency, len(targets)))
    pool = TaskPool(max_concurrent=conc)
    for n in targets:
        pool.submit(
            _prove_one_node, n,
            nodes=nodes, target_file=target_file, project_dir=project_dir,
            work_root=work_root, model=model, retries=node_retries, observer=observer,
            name=n.label,
        )
    named_results = await pool.wait_for_all()

    outcomes: dict[str, NodeOutcome] = {}
    proved: dict[str, str] = {}
    by_label = {name: result for name, result in named_results}
    for n in targets:
        r = by_label.get(n.label)
        if r is None:
            outcomes[n.label] = NodeOutcome(
                n.label, n.lean_name, False,
                diagnosis=Diagnosis(status="proof_too_hard", reason="task missing"),
            )
            continue
        if isinstance(r, BaseException):
            outcomes[n.label] = NodeOutcome(
                n.label, n.lean_name, False,
                diagnosis=Diagnosis(status="proof_too_hard", reason=f"error: {r}"),
            )
            continue
        outcomes[n.label] = r
        if r.solved and r.block is not None:
            proved[r.lean_name] = r.block

    if proved:
        commit = await commit_comment_bodies(target_file, proved, project_dir=project_dir)
        logger.info(
            "commit: {} accepted, {} reverted (final_ok={})",
            len(commit.committed), len(commit.rejected), commit.final_ok,
        )
        committed = set(commit.committed)
        for oc in outcomes.values():
            if oc.solved and oc.lean_name not in committed:
                oc.solved = False
                oc.diagnosis = Diagnosis(
                    status="proof_too_hard",
                    reason="proof did not survive commit (regressed the module)",
                )
    return outcomes

def _format_diagnostics(nodes: list[Node], outcomes: dict[str, NodeOutcome]) -> str:
    by_label = {n.label: n for n in nodes}
    lines: list[str] = []
    for label, oc in outcomes.items():
        if oc.solved or oc.diagnosis is None:
            continue
        d = oc.diagnosis
        node = by_label.get(label)
        sig = f" ({node.lean_name})" if node else ""
        helpers = (
            " | suggested: " + ", ".join(d.suggested_lemmas)
            if d.suggested_lemmas else ""
        )
        cex = f" | counterexample: {d.counterexample}" if d.counterexample else ""
        lines.append(f"- `{label}`{sig} — {d.status}: {d.reason}{helpers}{cex}")
    return "\n".join(lines) if lines else "(no diagnostics)"

def _goal_solved(target_file: Path, main_label: str | None) -> tuple[bool, list[Node]]:

    nodes = parse_nodes(target_file.read_text())
    goal = goal_node(nodes, main_label=main_label)
    solved = goal is not None and node_sorry_free(goal.block)
    return solved, nodes

def _validate_lake_target(project_dir: str | Path, target_file: str | Path) -> tuple[Path, Path]:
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
    return proj, target

async def run_blueprint_nl_in_dir_async(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    main_label: str | None = None,
    nl_proof: str | None = None,
    model: str | None = None,
    max_iterations: int = 8,
    node_concurrency: int = 8,
    node_retries: int = 4,
    skip_generation: bool = False,
    observer=None,
) -> BlueprintNLResult:

    proj, target = _validate_lake_target(project_dir, target_file)
    if observer is None:
        observer = maybe_create_project_mlflow_observer(
            proj,
            experiment_name="blueprint_nl",
        )
    target_rel = _rel_to_project(target, proj)

    existing = target.read_text() if target.exists() else ""
    has_plan = bool(parse_nodes(existing)) if existing else False
    if not skip_generation and not has_plan:
        gen = build_blueprint_nl_generator(
            model, project_path=proj, write_allowed_list=[target_rel]
        )
        if observer is not None:
            gen.observer = observer
        sess = Session()
        sess.state["session_id"] = "blueprint-nl-generator"
        await _drain(gen, build_blueprint_nl_generator_prompt(existing, nl_proof, target_rel), sess)

    solved, nodes = _goal_solved(target, main_label)
    logger.info("initial plan: {} nodes", len(nodes))

    iterations = 0
    for k in range(max_iterations):
        iterations = k + 1
        nodes = parse_nodes(target.read_text())
        outcomes = await _prove_all_nodes(
            nodes,
            target_file=target, project_dir=proj, model=model,
            concurrency=node_concurrency, node_retries=node_retries, observer=observer,
        )

        solved, nodes = _goal_solved(target, main_label)
        if solved:
            goal = goal_node(nodes, main_label=main_label)
            logger.info("target `{}` proved at iteration {}", goal.label, iterations)
            break

        diag_block = _format_diagnostics(nodes, outcomes)
        refiner = build_blueprint_nl_refiner(
            model, project_path=proj, write_allowed_list=[target_rel]
        )
        if observer is not None:
            refiner.observer = observer
        sess = Session()
        sess.state["session_id"] = f"blueprint-nl-refiner-{iterations}"
        await _drain(refiner, build_blueprint_nl_refiner_prompt(target_rel, diag_block), sess)
        solved, nodes = _goal_solved(target, main_label)
        if solved:
            break

    proved_labels = [n.label for n in nodes if node_sorry_free(n.block)]
    unproved_labels = [n.label for n in nodes if not node_sorry_free(n.block)]
    return BlueprintNLResult(
        solved=solved,
        project_dir=proj,
        target_file=target,
        iterations=iterations,
        proved_labels=proved_labels,
        unproved_labels=unproved_labels,
    )

def run_blueprint_nl_in_dir(
    project_dir: str | Path,
    *,
    target_file: str | Path,
    main_label: str | None = None,
    nl_proof: str | None = None,
    model: str | None = None,
    max_iterations: int = 8,
    node_concurrency: int = 8,
    node_retries: int = 4,
    skip_generation: bool = False,
    observer=None,
) -> BlueprintNLResult:

    return asyncio.run(
        run_blueprint_nl_in_dir_async(
            project_dir,
            target_file=target_file,
            main_label=main_label,
            nl_proof=nl_proof,
            model=model,
            max_iterations=max_iterations,
            node_concurrency=node_concurrency,
            node_retries=node_retries,
            skip_generation=skip_generation,
            observer=observer,
        )
    )

def run_blueprint_nl_on_file(
    target_file: str | Path,
    *,
    project_dir: str | Path | None = None,
    main_label: str | None = None,
    nl_proof: str | None = None,
    model: str | None = None,
    max_iterations: int = 8,
    node_concurrency: int = 8,
    node_retries: int = 4,
    skip_generation: bool = False,
    observer=None,
) -> BlueprintNLResult:

    root = Path(project_dir).resolve() if project_dir is not None else find_lake_root(target_file)
    return run_blueprint_nl_in_dir(
        root,
        target_file=Path(target_file).resolve(),
        main_label=main_label,
        nl_proof=nl_proof,
        model=model,
        max_iterations=max_iterations,
        node_concurrency=node_concurrency,
        node_retries=node_retries,
        skip_generation=skip_generation,
        observer=observer,
    )
