from __future__ import annotations

import asyncio
import subprocess
from pathlib import Path
from typing import Any, Callable

from ...common.lean_diagnostics import count_sorry
from ..blueprint_architect.blueprint import Diagnosis
from ..blueprint_architect.verify import verify_blueprint

def make_submit_diagnosis_tool() -> Callable:


    def submit_diagnosis(
        status: str,
        reason: str,
        suggested_lemmas: str = "",
        counterexample: str = "",
        tool_context: Any = None,
    ) -> str:

        st = "statement_wrong" if "wrong" in status.lower() else "proof_too_hard"
        diag = Diagnosis(
            status=st,
            reason=reason,
            suggested_lemmas=[s.strip() for s in suggested_lemmas.split(",") if s.strip()],
            counterexample=counterexample,
        )
        if tool_context is not None:
            tool_context.state["_architect_diagnosis"] = diag.as_dict()
            tool_context.escalate = True
            tool_context.state["_escalate"] = True
        return f"Diagnosis recorded ({st}). Stop here."

    return submit_diagnosis

def make_check_lean_tool(file_path: str | Path, project_dir: str | Path) -> Callable:

    file_path = Path(file_path)

    async def check_lean() -> str:

        res = await verify_blueprint(file_path, project_dir=project_dir)
        n_sorry = count_sorry(file_path.read_text())
        head = "No errors." if res.ok else res.summary()
        return f"{head}\nRemaining `sorry` in file: {n_sorry}"

    return check_lean

def make_lake_build_tool(project_dir: str | Path, target: str = "") -> Callable:

    project_dir = str(project_dir)
    args = ["lake", "build"] + ([target] if target else [])

    async def lake_build() -> str:

        try:
            proc = await asyncio.to_thread(
                subprocess.run,
                args,
                cwd=project_dir,
                capture_output=True,
                text=True,
                timeout=1200,
            )
        except subprocess.TimeoutExpired:
            return "lake build timed out (>1200s)."
        out = (proc.stdout + proc.stderr).strip()
        ok = proc.returncode == 0
        tail = "\n".join(out.splitlines()[-40:])
        return ("BUILD OK\n" if ok else "BUILD FAILED\n") + tail

    return lake_build
