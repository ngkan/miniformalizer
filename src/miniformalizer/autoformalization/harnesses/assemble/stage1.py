from __future__ import annotations

import asyncio
import json
import shutil
import sys
from dataclasses import dataclass
from pathlib import Path

from .agents.statements_extractor import build_statements_extractor
from .agents.statements_linker import build_statements_linker
from ....agent_sdk.events import Final
from ....agent_sdk.runner import run_agent
from ....project_setup import setup_lean_project
from ....schema import LatexManifest, LatexStatement

@dataclass
class Stage1PipelineResult:
    project_dir: Path
    manifest_path: Path
    manifest: LatexManifest

    @property
    def statements(self) -> list[LatexStatement]:
        return self.manifest.statements

async def _collect_final(agent, prompt: str) -> str:

    last_text = ""
    async for event in agent.run(prompt):
        if isinstance(event, Final):
            last_text = event.text
    if not last_text:
        raise RuntimeError(f"Agent {agent.name} produced no output")
    return last_text

def _extract_json(text: str) -> str:

    text = text.strip()
    if text.startswith("```"):
        first_nl = text.find("\n")
        if first_nl != -1:
            text = text[first_nl + 1 :]
        if text.rstrip().endswith("```"):
            text = text.rstrip()[: text.rstrip().rfind("```")]
    return text.strip()

def _parse_manifest(json_text: str) -> tuple[LatexManifest | None, str | None]:
    try:
        data = json.loads(_extract_json(json_text))
        return LatexManifest.from_dict(data), None
    except (json.JSONDecodeError, TypeError, KeyError) as exc:
        return None, str(exc)

def _manifests_structurally_equal(prev_json: str, new_json: str) -> bool:

    try:
        prev = json.loads(_extract_json(prev_json))
        new = json.loads(_extract_json(new_json))
    except json.JSONDecodeError:
        return False

    prev_stmts = prev.get("statements", [])
    new_stmts = new.get("statements", [])
    if len(prev_stmts) != len(new_stmts):
        return False

    prev_by_label = {s.get("label"): s for s in prev_stmts}
    new_by_label = {s.get("label"): s for s in new_stmts}
    if set(prev_by_label) != set(new_by_label):
        return False
    for label in prev_by_label:
        p, n = prev_by_label[label], new_by_label[label]
        if set(p.get("extracted_labels", [])) != set(n.get("extracted_labels", [])):
            return False
        if p.get("role") != n.get("role"):
            return False
    return True

async def _run_extractor_with_review(
    tex_path: Path,
    model: str | None,
    max_reviews: int,
    log: bool,
) -> str:

    agent = build_statements_extractor(model=model, tex_path=tex_path)
    try:
        prompt = (
            f"Read the LaTeX source at {tex_path} and extract all formalizable "
            "statements with role classifications. Output the complete LatexManifest JSON."
        )
        if log:
            print(f"  [1a] Extracting statements from {tex_path}...", file=sys.stderr)
        manifest_json = await _collect_final(agent, prompt)

        for i in range(max_reviews):
            review_prompt = (
                "Re-read the source. Here is your previous output:\n\n"
                f"{manifest_json}\n\n"
                "Did you miss any definitions, lemmas, or propositions? "
                "Are any roles misclassified? Return the corrected LatexManifest JSON."
            )
            if log:
                print(
                    f"  [1a] Self-review iteration {i + 1}/{max_reviews}...",
                    file=sys.stderr,
                )
            new_json = await _collect_final(agent, review_prompt)
            if _manifests_structurally_equal(manifest_json, new_json):
                if log:
                    print(f"  [1a] Converged after {i + 1} review(s).", file=sys.stderr)
                break
            manifest_json = new_json
        else:
            if log:
                print(f"  [1a] Review cap ({max_reviews}) reached.", file=sys.stderr)
        return manifest_json
    finally:
        await agent.aclose()

async def _run_linker(
    manifest_json: str,
    tex_path: Path | None,
    model: str | None,
    log: bool,
) -> str:

    import shutil as _shutil
    import tempfile

    with tempfile.TemporaryDirectory(prefix="miniformalizer_linker_") as tmp:
        tmp_dir = Path(tmp)
        manifest_file = tmp_dir / "manifest.json"
        manifest_file.write_text(manifest_json)

        if tex_path is not None:
            latex_dest = tmp_dir / "latex"
            if tex_path.is_dir():
                _shutil.copytree(tex_path, latex_dest)
            else:
                latex_dest.mkdir()
                _shutil.copy(tex_path, latex_dest / tex_path.name)

        agent = build_statements_linker(model=model, project_dir=tmp_dir, use_memory=True)
        try:
            if log:
                print("  [1b] Linking dependencies...", file=sys.stderr)
            await run_agent(
                agent,
                "Read manifest.json and enrich every statement with kind-tagged "
                "dependencies. Write the enriched manifest back to manifest.json, "
                "then call submit_manifest().",
            )
        finally:
            await agent.aclose()

        if not manifest_file.exists():
            raise RuntimeError("StatementsLinker did not write manifest.json")
        linked = manifest_file.read_text()

    manifest, error = _parse_manifest(linked)
    if manifest is None:
        raise ValueError(f"Linker output invalid: {error}")
    return linked

async def extract_manifest_async(
    tex_path: str | Path,
    out_path: str | Path,
    *,
    model: str | None = None,
    max_reviews: int = 3,
    link: bool = True,
    log: bool = True,
) -> LatexManifest:

    tex = Path(tex_path).resolve()
    if not tex.exists():
        raise FileNotFoundError(f"Source not found: {tex}")

    manifest_json = await _run_extractor_with_review(tex, model, max_reviews, log)
    if link:
        manifest_json = await _run_linker(manifest_json, tex, model, log)

    manifest, error = _parse_manifest(manifest_json)
    if manifest is None:
        raise ValueError(f"Final manifest validation failed: {error}")

    out = Path(out_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    manifest.save_to_json(str(out))
    if log:
        print(f"  [1] Wrote manifest to {out}", file=sys.stderr)
    return manifest

def extract_manifest(
    tex_path: str | Path,
    out_path: str | Path,
    *,
    model: str | None = None,
    max_reviews: int = 3,
    link: bool = True,
    log: bool = True,
) -> LatexManifest:

    return asyncio.run(
        extract_manifest_async(
            tex_path, out_path,
            model=model, max_reviews=max_reviews, link=link, log=log,
        )
    )

async def _extract_statements(
    project_dir: Path,
    tex_rel: str,
    is_dir: bool,
    model: str | None,
) -> list[dict]:

    agent = build_statements_extractor(model=model, project_dir=project_dir, use_memory=True)
    if is_dir:
        prompt = (
            f"List the directory `{tex_rel}` to find all .tex files, then read each one. "
            "Extract all mathematical concepts across the entire paper into the JSON "
            "schema described in your instructions. Finish by writing the JSON to "
            "`manifest.json` at the project root via `write_file`."
        )
    else:
        prompt = (
            f"Read the file `{tex_rel}` and extract all mathematical concepts into the "
            "JSON schema described in your instructions. Finish by writing the JSON to "
            "`manifest.json` at the project root via `write_file`."
        )

    await run_agent(agent, prompt, log_dir=project_dir)
    manifest_path = project_dir / "manifest.json"
    if not manifest_path.exists():
        raise RuntimeError(
            f"StatementsExtractor did not write {manifest_path}. Check the agent log."
        )
    data = json.loads(manifest_path.read_text())
    if isinstance(data, dict):
        return data.get("statements", [])
    if isinstance(data, list):
        return data
    return []

async def _link_statements(project_dir: Path, model: str | None, log: bool) -> None:

    agent = build_statements_linker(model=model, project_dir=project_dir, use_memory=True)
    try:
        if log:
            print("\n=== Linking dependencies ===")
        await run_agent(
            agent,
            "Read manifest.json and enrich every statement with kind-tagged "
            "dependencies. Write the enriched manifest back to manifest.json, "
            "then call submit_manifest().",
            log_dir=project_dir,
        )
    finally:
        await agent.aclose()

def _to_manifest(statements: list[dict], src: str) -> LatexManifest:

    lean_stmts: list[LatexStatement] = []
    for i, s in enumerate(statements):
        label = s.get("label") or s.get("name") or f"stmt_{i}"
        env = s.get("kind") or s.get("env") or "theorem"
        content = s.get("body") or s.get("content") or ""
        role = s.get("category") or "novel"
        if role not in ("preliminary", "prior", "novel"):
            role = "novel"
        lean_stmts.append(LatexStatement(
            src=src,
            index=i,
            name=label,
            env=env,
            extracted_latex_labels=[label],
            content=content,
            role=role,
        ))
    return LatexManifest(src=src, statements=lean_stmts)

def _normalize_manifest(manifest_path: Path, fallback_src: str, raw_statements: list[dict]) -> LatexManifest:
    raw = json.loads(manifest_path.read_text())
    if isinstance(raw, dict) and "statements" in raw:
        manifest = LatexManifest.from_dict({**raw, "src": raw.get("src") or fallback_src})
    else:
        manifest = _to_manifest(raw_statements, src=fallback_src)
    manifest.save_to_json(str(manifest_path))
    return manifest

def _copy_tex_source(tex_source: Path, project_dir: Path) -> Path:
    tex_dest = project_dir / "latex" / tex_source.name
    if not tex_dest.exists():
        if tex_source.is_dir():
            shutil.copytree(tex_source, tex_dest)
        else:
            tex_dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(tex_source, tex_dest)
    return tex_dest

async def run_stage1_async(
    tex_source: Path,
    parent: Path,
    name: str,
    *,
    model: str | None = None,
    link: bool = True,
    clean: bool = False,
    log: bool = True,
) -> Stage1PipelineResult:

    tex_source = Path(tex_source).resolve()
    if not tex_source.exists():
        raise FileNotFoundError(tex_source)

    parent = Path(parent)
    project_dir = parent / name
    if clean and project_dir.exists():
        shutil.rmtree(project_dir)
    parent.mkdir(parents=True, exist_ok=True)

    if log:
        print(f"=== Setting up Lean project: {name} ===")
    project_dir = setup_lean_project(parent, name)

    tex_dest = _copy_tex_source(tex_source, project_dir)
    if log:
        print(f"[copied] {tex_source.name} → {tex_dest}")
        print(f"\n=== Extracting statements from {tex_source.name} ===")

    tex_rel = str(tex_dest.relative_to(project_dir))
    raw_statements = await _extract_statements(
        project_dir, tex_rel, tex_source.is_dir(), model
    )

    manifest_path = project_dir / "manifest.json"
    manifest = _normalize_manifest(manifest_path, tex_source.name, raw_statements)
    if log:
        print(f"[saved] {manifest_path}")
        _summarize(raw_statements)

    if link:
        await _link_statements(project_dir, model, log)
        manifest = _normalize_manifest(manifest_path, tex_source.name, raw_statements)
        if log:
            print(f"[linked] {manifest_path}")

    return Stage1PipelineResult(
        project_dir=project_dir,
        manifest_path=manifest_path,
        manifest=manifest,
    )

def run_link(
    project_dir: str | Path,
    *,
    model: str | None = None,
    log: bool = True,
) -> None:

    asyncio.run(_link_statements(Path(project_dir), model, log))

def run_stage1(
    tex_source: Path,
    parent: Path,
    name: str,
    *,
    model: str | None = None,
    link: bool = True,
    clean: bool = False,
    log: bool = True,
) -> Stage1PipelineResult:

    return asyncio.run(
        run_stage1_async(
            tex_source, parent, name,
            model=model, link=link, clean=clean, log=log,
        )
    )

def _summarize(statements: list[dict]) -> None:
    preliminary = [s for s in statements if s.get("role") == "preliminary"]
    prior = [s for s in statements if s.get("role") == "prior"]
    novel = [s for s in statements if s.get("role") == "novel"]
    print(f"Preliminary                : {len(preliminary)}")
    print(f"Prior results              : {len(prior)}")
    print(f"Novel contributions        : {len(novel)}")
