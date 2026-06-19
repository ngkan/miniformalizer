from __future__ import annotations

import asyncio
from textwrap import dedent

import pytest

from miniformalizer.agent_sdk.events import Final
from miniformalizer.agent_sdk.session import Session
from miniformalizer.autoformalization.harnesses.blueprint_architect import runner as runner_mod
from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
    AgentRunFailed,
    AgentTransportError,
    _collect_final,
    _module_format_problem,
    _run_agent,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    context_parent_block,
    load_pinned_specs,
    module_decl_specs,
    node_sorry_free,
    pinned_spec_problems,
    save_pinned_specs,
    statement_prefix,
    validate_node_block,
)

class FakeAgent:


    def __init__(self, finals: list[Final | None]):
        self._finals = list(finals)
        self.prompts: list[str] = []
        self.sessions: list[Session | None] = []

    async def run(self, prompt: str, session: Session | None = None):
        self.prompts.append(prompt)
        self.sessions.append(session)
        final = self._finals.pop(0)
        if final is not None:
            yield final

def _ok(text: str) -> Final:
    return Final(author="fake", text=text)

def _err(kind: str, text: str = "(error: boom)") -> Final:
    return Final(author="fake", text=text, is_error=True, error_kind=kind)

@pytest.fixture(autouse=True)
def _no_backoff(monkeypatch):


    async def instant(_delay):
        return None

    monkeypatch.setattr(runner_mod.asyncio, "sleep", instant)

def test_collect_final_returns_final_event():
    agent = FakeAgent([_ok("answer")])
    final = asyncio.run(_collect_final(agent, "p", Session()))
    assert final.text == "answer" and not final.is_error

def test_collect_final_raises_on_llm_exception():
    agent = FakeAgent([_err("llm_exception")])
    with pytest.raises(AgentTransportError):
        asyncio.run(_collect_final(agent, "p", Session()))

def test_collect_final_raises_when_no_final():
    agent = FakeAgent([None])
    with pytest.raises(AgentTransportError):
        asyncio.run(_collect_final(agent, "p", Session()))

def test_collect_final_returns_budget_error_final():

    agent = FakeAgent([_err("max_tool_calls", "(max_tool_calls reached)")])
    final = asyncio.run(_collect_final(agent, "p", Session()))
    assert final.is_error and final.error_kind == "max_tool_calls"

def test_run_agent_recovers_after_transport_failure():
    agent = FakeAgent([_err("llm_exception"), _ok("answer")])
    text = asyncio.run(_run_agent(lambda: agent, "p", Session))
    assert text == "answer"
    assert len(agent.prompts) == 2

    assert agent.prompts[1] == "p"

def test_run_agent_transport_exhaustion_raises():
    agent = FakeAgent([_err("llm_exception")])
    with pytest.raises(AgentTransportError):
        asyncio.run(_run_agent(lambda: agent, "p", Session, transport_retries=0))

def test_run_agent_budget_final_retries_with_feedback():
    agent = FakeAgent([_err("max_tool_calls", "(max_tool_calls reached)"), _ok("answer")])
    text = asyncio.run(_run_agent(lambda: agent, "p", Session))
    assert text == "answer"
    assert "max_tool_calls" in agent.prompts[1]

def test_run_agent_validate_feedback_loop():
    agent = FakeAgent([_ok("garbage"), _ok("good")])

    def validate(text: str) -> str | None:
        return None if text == "good" else "not lean"

    text = asyncio.run(_run_agent(lambda: agent, "p", Session, validate=validate))
    assert text == "good"
    assert "not lean" in agent.prompts[1]

    assert "garbage" not in agent.prompts[1]

def test_run_agent_validate_retry_is_warm_same_session():

    agent = FakeAgent([_ok("bad"), _ok("good")])
    sessions: list[Session] = []

    def make_session() -> Session:
        s = Session()
        sessions.append(s)
        return s

    def validate(text: str) -> str | None:
        return None if text == "good" else "fix it"

    text = asyncio.run(_run_agent(lambda: agent, "p", make_session, validate=validate))
    assert text == "good"

    assert len(sessions) == 1
    assert agent.sessions[0] is agent.sessions[1] is sessions[0]

def test_run_agent_budget_retry_is_cold_and_seeds_draft():

    draft_final = _ok("here goes\n```lean\ntheorem t : True := by trivial\n```")

    agent = FakeAgent([draft_final])

    class DraftThenBudget:
        def __init__(self):
            self.prompts: list[str] = []
            self.sessions: list[Session] = []
            self._n = 0

        async def run(self, prompt: str, session: Session | None = None):
            self.prompts.append(prompt)
            self.sessions.append(session)
            self._n += 1
            if self._n == 1:
                session.append(
                    {"role": "assistant",
                     "content": "```lean\ntheorem t : True := by trivial\n```"}
                )
                yield _err("max_context", "(max_context)")
            else:
                yield _ok("done")

    da = DraftThenBudget()
    text = asyncio.run(_run_agent(lambda: da, "p", Session, validate=lambda t: None))
    assert text == "done"

    assert da.sessions[0] is not da.sessions[1]

    assert "theorem t : True" in da.prompts[1]
    assert "continue from THIS" in da.prompts[1]

def test_run_agent_format_exhaustion_raises():
    agent = FakeAgent([_ok("garbage")])
    with pytest.raises(AgentRunFailed):
        asyncio.run(
            _run_agent(
                lambda: agent, "p", Session,
                validate=lambda _t: "bad", format_retries=0,
            )
        )

CANONICAL = dedent(
    """\
    @[blueprint (statement := /-- the def of left identity for addition -/)
      (proof := /-- by induction, citing `lemma helper` -/)]
    theorem MyNat.zero_add (n : MyNat) : 0 + n = n := by
      sorry_using [MyNat.add_succ]
    """
)

def test_validate_node_block_accepts_faithful_proof():
    block = dedent(
        """\
        @[blueprint (statement := /-- the def of left identity for addition -/)]
        theorem MyNat.zero_add (n : MyNat) : 0 + n = n := by
          have h : True := trivial
          induction n <;> simp_all
        """
    )
    assert validate_node_block(block, CANONICAL, "MyNat.zero_add") is None

def test_validate_node_block_rejects_extra_declaration():
    block = dedent(
        """\
        lemma helper : True := trivial

        @[blueprint (statement := /-- … -/)]
        theorem MyNat.zero_add (n : MyNat) : 0 + n = n := by
          exact helper.elim trivial
        """
    )
    problem = validate_node_block(block, CANONICAL, "MyNat.zero_add")
    assert problem is not None and "ONE declaration" in problem

def test_validate_node_block_rejects_wrong_name():
    block = "@[blueprint]\ntheorem other (n : MyNat) : 0 + n = n := by trivial"
    problem = validate_node_block(block, CANONICAL, "MyNat.zero_add")
    assert problem is not None and "MyNat.zero_add" in problem

def test_validate_node_block_rejects_weakened_statement():
    block = "@[blueprint]\ntheorem MyNat.zero_add : True := by trivial"
    problem = validate_node_block(block, CANONICAL, "MyNat.zero_add")
    assert problem is not None and "statement" in problem.lower()

def test_validate_node_block_rejects_axiom_smuggling():
    block = dedent(
        """\
        @[blueprint]
        theorem MyNat.zero_add (n : MyNat) : 0 + n = n := by
          exact magic n
        axiom magic : ∀ n : MyNat, 0 + n = n
        """
    )
    problem = validate_node_block(block, CANONICAL, "MyNat.zero_add")
    assert problem is not None

def test_validate_node_block_rejects_sorry_ax_smuggling():

    for body in ("sorryAx _", "Lean.sorryAx _ true"):
        block = f"@[blueprint (statement := /-- t -/)]\ntheorem t : True := {body}\n"
        problem = validate_node_block(block, "", "t")
        assert problem is not None and "sorryAx" in problem

def test_validate_node_block_ignores_decl_words_in_comments():

    block = dedent(
        """\
        @[blueprint (statement := /-- recall the lemma about def of addition -/)]
        -- this theorem uses the def of MyNat
        theorem MyNat.zero_add (n : MyNat) : 0 + n = n := by
          induction n <;> simp_all
        """
    )
    assert validate_node_block(block, CANONICAL, "MyNat.zero_add") is None

def test_context_parent_block_elides_lemma_proof_to_sorry():

    block = (
        "@[blueprint (statement := /-- prod is odd -/)]\n"
        "lemma odd_prod (k r : Nat) : ¬ 2 ∣ p k r := by\n"
        "  apply odd_mul ih (g_odd k r)\n"
    )
    out = context_parent_block(block)
    assert out.rstrip().endswith(":= sorry")
    assert "odd_mul" not in out and "g_odd" not in out
    assert "lemma odd_prod (k r : Nat) : ¬ 2 ∣ p k r" in out

def test_context_parent_block_keeps_definition_body():

    block = (
        "@[blueprint (statement := /-- gcd -/)]\n"
        "def g (k : Nat) : Nat := Nat.gcd (2*k + 1) 3\n"
    )
    assert context_parent_block(block) == block

def test_statement_prefix_stops_at_top_level_assign():
    a = "theorem foo (n : Nat) : n = n := by rfl"
    b = "theorem foo (n : Nat) : n = n := by\n  simp"
    assert statement_prefix(a) == statement_prefix(b)

    assert statement_prefix(a).endswith("n=n")

def test_statement_prefix_skips_binder_default_assign():
    block = "def foo (n : Nat := 0) : Nat := n + 1"
    assert statement_prefix(block) == "def foo(n:Nat:=0):Nat"

def test_statement_prefix_ignores_attribute_and_comments():
    a = "@[blueprint (statement := /-- words -/)]\ntheorem foo : True := by trivial"
    b = "-- a comment\ntheorem foo : True := by exact True.intro"
    assert statement_prefix(a) == statement_prefix(b) == "theorem foo:True"

def test_statement_prefix_ignores_incidental_operator_spacing():

    spaced = "lemma f {m : ℕ} : ∑ i : Fin (m + 2), level m i j > 0 = A i j ≠ 0 := by x"
    tight = "lemma f {m : ℕ} : ∑ i : Fin (m+2), level m i j >0 = A i j ≠0 := by x"
    assert statement_prefix(spaced) == statement_prefix(tight)

def test_statement_prefix_folds_ascii_unicode_notation():

    ascii_ = "lemma f (n : Nat) : n <= n -> True /\\ True := by x"
    uni = "lemma f (n : ℕ) : n ≤ n → True ∧ True := by x"
    assert statement_prefix(ascii_) == statement_prefix(uni)

    assert statement_prefix("lemma f : A <-> B := x") == statement_prefix(
        "lemma f : A ↔ B := x"
    )
    assert statement_prefix("lemma f : A <-> B := x") != statement_prefix(
        "lemma f : A -> B := x"
    )

def test_statement_prefix_keeps_identifier_application_spacing():

    a = "lemma f : if p then 1 else 0 := by x"
    b = "lemma f : if p then 1 else0 := by x"
    assert statement_prefix(a) != statement_prefix(b)
    assert "A i j" in statement_prefix("lemma f : A i j = 0 := by x")

def test_node_sorry_free_admit_word_boundary():
    assert not node_sorry_free("theorem t : True := by admit")
    assert node_sorry_free("theorem admittance : True := by trivial")

def test_module_format_rejects_error_text():
    assert _module_format_problem("(error: connection reset)") is not None

def test_module_format_rejects_fence_without_nodes():
    assert _module_format_problem("```lean\nimport Mathlib\n```") is not None

def test_module_format_accepts_blueprint_module():
    text = dedent(
        """\
        Here is the module:
        ```lean
        import Architect

        @[blueprint (statement := /-- t -/)]
        theorem t : True := by sorry
        ```
        """
    )
    assert _module_format_problem(text) is None

_PLAIN_PUTNAM = dedent(
    """\
    import Mathlib

    def b : Nat -> Int
    | 0 => 0
    | n + 1 => 2 * (b n) ^ 2 + b n + 1

    theorem putnam_2025_a6 (k : Nat) (hk : 1 <= k) :
        (2 ^ (2 * k + 2) : Int) = (2 ^ (2 * k + 2) : Int) := by sorry
    """
)

def test_pinned_specs_roundtrip(tmp_path):
    specs = module_decl_specs(_PLAIN_PUTNAM)
    assert {s.name for s in specs} == {"b", "putnam_2025_a6"}
    sidecar = tmp_path / "problem.pinned.json"
    save_pinned_specs(sidecar, specs)
    assert load_pinned_specs(sidecar) == specs

def test_load_pinned_specs_missing_returns_empty(tmp_path):
    assert load_pinned_specs(tmp_path / "absent.json") == []

def test_load_pinned_specs_corrupt_returns_empty(tmp_path):
    bad = tmp_path / "problem.pinned.json"
    bad.write_text("not json {")
    assert load_pinned_specs(bad) == []

def test_reloaded_pin_still_flags_dropped_target(tmp_path):

    specs = module_decl_specs(_PLAIN_PUTNAM)
    sidecar = tmp_path / "problem.pinned.json"
    save_pinned_specs(sidecar, specs)
    reloaded = load_pinned_specs(sidecar)

    dropped_target = dedent(
        """\
        import Architect

        @[blueprint (statement := /-- b -/)]
        def b : Nat -> Int
        | 0 => 0
        | n + 1 => 2 * (b n) ^ 2 + b n + 1

        @[blueprint (statement := /-- helper -/)]
        theorem main_div (k : Nat) (hk : 1 <= k) : True := by trivial
        """
    )
    problems = pinned_spec_problems(reloaded, dropped_target)
    assert any("putnam_2025_a6" in p for p in problems)
