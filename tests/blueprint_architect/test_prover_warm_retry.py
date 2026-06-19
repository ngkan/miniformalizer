from __future__ import annotations

import asyncio
from types import SimpleNamespace

import pytest

from miniformalizer.agent_sdk.events import Final
from miniformalizer.agent_sdk.session import Session
from miniformalizer.autoformalization.harnesses.blueprint_architect import runner as rm

class ScriptedProver:


    def __init__(self, finals: list[Final]):
        self._finals = list(finals)
        self.prompts: list[str] = []
        self.sessions: list[Session] = []
        self.observer = None

    async def run(self, prompt: str, session: Session | None = None):
        self.prompts.append(prompt)
        self.sessions.append(session)

        if session is not None:
            session.append({"role": "user", "content": prompt})
        final = self._finals.pop(0)
        if session is not None:
            session.append({"role": "assistant", "content": final.text})
        yield final

def _fenced(body: str) -> Final:
    return Final(author="prover", text=f"```lean\n{body}\n```")

@pytest.fixture(autouse=True)
def _no_backoff(monkeypatch):
    async def instant(_delay):
        return None

    monkeypatch.setattr(rm.asyncio, "sleep", instant)

def _stub_collaborators(monkeypatch, prover, compile_results):

    monkeypatch.setattr(rm, "build_node_prover", lambda **_kw: prover)
    monkeypatch.setattr(
        rm, "_restricted_context",
        lambda *a, **k: ("open Foo", [], [], "theorem t : True := by sorry"),
    )
    monkeypatch.setattr(rm, "validate_node_block", lambda *a, **k: None)
    monkeypatch.setattr(rm, "node_sorry_free", lambda _b: True)
    monkeypatch.setattr(rm, "strip_diagnosis", lambda b: b)

    results = iter(compile_results)

    async def fake_check(*_a, **_k):
        return next(results)

    monkeypatch.setattr(rm, "_check_via_pool", fake_check)

def _run_prover(retries=3):
    node = SimpleNamespace(
        label="thm:t", lean_names=["t"], statement_text="t holds", proof_text="",
    )
    project = SimpleNamespace(main_module_file="X.lean", project_dir="/tmp/x")
    return asyncio.run(
        rm._prove_one_node(
            node, bp=None, project=project, canonical_text="",
            model=None, retries=retries, observer=None, pantograph_pool=None,
        )
    )

def test_prover_warm_corrects_typo_in_same_session(monkeypatch):

    prover = ScriptedProver([
        _fenced("-- DRAFT_MARKER\ntheorem t : True := by oops"),
        _fenced("theorem t : True := by trivial"),
    ])
    _stub_collaborators(
        monkeypatch, prover,
        compile_results=[(False, "compile error: bad tactic"), (True, "")],
    )

    outcome = _run_prover()

    assert outcome.solved and outcome.attempts == 2

    assert prover.sessions[0] is prover.sessions[1]

    assert "DRAFT_MARKER" not in prover.prompts[1]

    assert "compile error: bad tactic" in prover.prompts[1]

def test_prover_diagnosis_header_stops_immediately(monkeypatch):
    prover = ScriptedProver([
        Final(author="prover", text="```lean\n-- DIAGNOSIS: proof_too_hard\n"
              "-- REASON: needs a lemma we don't have\ntheorem t : True := by sorry\n```"),
    ])
    _stub_collaborators(monkeypatch, prover, compile_results=[])

    outcome = _run_prover()

    assert not outcome.solved and outcome.attempts == 1
    assert outcome.diagnosis is not None
    assert len(prover.prompts) == 1
