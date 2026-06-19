from __future__ import annotations

import asyncio
from textwrap import dedent

from miniformalizer.agent_sdk.events import Final
from miniformalizer.agent_sdk.session import Session
from miniformalizer.autoformalization.harnesses.blueprint_architect.blueprint import (
    Blueprint,
    Node,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.project import (
    BuildOutcome,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.runner import (
    _generate_blueprint,
    _run_architect_loop,
)
from miniformalizer.autoformalization.harnesses.blueprint_architect.verify import (
    node_shape_problems,
)

GOOD_MODULE = dedent(
    """\
    import Architect

    @[blueprint (statement := /-- the def of foo -/)]
    def foo : Nat := 0

    @[blueprint (statement := /-- foo is zero -/)
      (proof := /-- unfold `foo` -/)]
    theorem t : foo = 0 := by
      sorry_using []
    """
)

def test_shape_accepts_well_formed_module():
    assert node_shape_problems(GOOD_MODULE) == []

def test_shape_accepts_theorem_without_proof_part():

    module = dedent(
        """\
        @[blueprint (statement := /-- t -/)]
        theorem t : True := by
          sorry_using []
        """
    )
    assert node_shape_problems(module) == []

def test_shape_accepts_proved_theorem_without_proof_part():

    module = dedent(
        """\
        @[blueprint (statement := /-- t -/)]
        theorem t : True := trivial
        """
    )
    assert node_shape_problems(module) == []

def test_shape_rejects_bare_sorry_body():
    module = dedent(
        """\
        @[blueprint (statement := /-- t -/) (proof := /-- p -/)]
        theorem t : True := by
          sorry
        """
    )
    problems = node_shape_problems(module)
    assert any("sorry_using" in p for p in problems)

def test_shape_rejects_definition_with_sorry():
    module = dedent(
        """\
        @[blueprint (statement := /-- d -/)]
        def d : Nat := sorry
        """
    )
    problems = node_shape_problems(module)
    assert any("real, sorry-free body" in p for p in problems)

def test_shape_rejects_missing_statement_part():
    module = "@[blueprint]\ndef d : Nat := 0\n"
    problems = node_shape_problems(module)
    assert any("statement :=" in p for p in problems)

class FakeAgent:
    def __init__(self, finals: list[Final]):
        self._finals = list(finals)
        self.prompts: list[str] = []

    async def run(self, prompt: str, session: Session | None = None):
        self.prompts.append(prompt)
        yield self._finals.pop(0)

class StubProject:


    def __init__(self, module_file, graphs: list[tuple[Blueprint, BuildOutcome]]):
        self.project_dir = module_file.parent
        self.main_module_file = module_file
        self._graphs = list(graphs)
        self.graph_calls = 0

    async def graph(self, *, main_label=None):
        self.graph_calls += 1
        return self._graphs.pop(0)

def _good_graph() -> tuple[Blueprint, BuildOutcome]:
    foo = Node(label="foo", lean_names=["foo"], env="definition")
    t = Node(
        label="thm:t", lean_names=["t"], env="theorem",
        has_proof=True, statement_uses=["foo"],
    )
    return Blueprint(nodes=[foo, t], main_label="thm:t"), BuildOutcome(True, "")

def _fenced(module: str) -> Final:
    return Final(author="gen", text=f"```lean\n{module}```")

def test_generate_accepts_gated_module(tmp_path):
    module_file = tmp_path / "Target.lean"
    module_file.write_text("theorem t : foo = 0 := by sorry\n")
    project = StubProject(module_file, [_good_graph()])
    agent = FakeAgent([_fenced(GOOD_MODULE)])

    bp = asyncio.run(
        _generate_blueprint(
            project,
            statement="theorem t : foo = 0 := by sorry",
            nl_proof=None,
            module_path="Target.lean",
            make_generator=lambda: agent,
            make_session=Session,
            main_label="thm:t",
        )
    )
    assert bp is not None and bp.main().label == "thm:t"
    assert "sorry_using []" in module_file.read_text()

def test_generate_retries_on_shape_problem_then_succeeds(tmp_path):
    bad = "@[blueprint (statement := /-- t -/)]\ntheorem t : foo = 0 := by\n  sorry\n"
    module_file = tmp_path / "Target.lean"
    module_file.write_text("original")
    project = StubProject(module_file, [_good_graph()])
    agent = FakeAgent([_fenced(bad), _fenced(GOOD_MODULE)])

    bp = asyncio.run(
        _generate_blueprint(
            project,
            statement="",
            nl_proof=None,
            module_path="Target.lean",
            make_generator=lambda: agent,
            make_session=Session,
            main_label="thm:t",
        )
    )
    assert bp is not None

    assert "an unproven body must be" in agent.prompts[1]

    assert "theorem t : foo = 0 := by" not in agent.prompts[1]
    assert project.graph_calls == 1

def test_generate_rejects_changed_target_statement(tmp_path):
    module_file = tmp_path / "Target.lean"
    original = "theorem t : foo = 1 := by sorry\n"
    module_file.write_text(original)

    project = StubProject(module_file, [_good_graph()] * 5)
    agent = FakeAgent([_fenced(GOOD_MODULE)] * 5)

    bp = asyncio.run(
        _generate_blueprint(
            project,
            statement="theorem t : foo = 1 := by sorry",
            nl_proof=None,
            module_path="Target.lean",
            make_generator=lambda: agent,
            make_session=Session,
            main_label="thm:t",
        )
    )
    assert bp is None
    assert module_file.read_text() == original
    assert "must keep its exact statement" in agent.prompts[1]

    assert project.graph_calls == 0

def test_generate_export_failure_restores_original(tmp_path):
    module_file = tmp_path / "Target.lean"
    original = "theorem t : foo = 0 := by sorry\n"
    module_file.write_text(original)
    failed = (Blueprint(nodes=[]), BuildOutcome(False, "elaboration error"))
    project = StubProject(module_file, [failed] * 5)
    agent = FakeAgent([_fenced(GOOD_MODULE)] * 5)

    bp = asyncio.run(
        _generate_blueprint(
            project,
            statement="",
            nl_proof=None,
            module_path="Target.lean",
            make_generator=lambda: agent,
            make_session=Session,
            main_label="thm:t",
            generation_retries=2,
        )
    )
    assert bp is None
    assert module_file.read_text() == original

    assert project.graph_calls == 3

def test_existing_blueprint_export_failure_aborts_before_proving(tmp_path):
    module_file = tmp_path / "Target.lean"
    module_file.write_text("@[blueprint]\ntheorem t : True := by\n  sorry_using []\n")
    failed = (Blueprint(nodes=[]), BuildOutcome(False, "dependency build failed"))
    project = StubProject(module_file, [failed])

    result = asyncio.run(
        _run_architect_loop(
            "",
            project=project,
            nl_proof=None,
            main_label="thm:t",
            max_iterations=3,
            node_concurrency=1,
            node_retries=0,
            model=None,
            skip_generation=True,
            annotate=False,
            goal="main",
            observer=None,
            pantograph_pool=object(),
        )
    )

    assert result.solved is False
    assert result.iterations == 0
    assert project.graph_calls == 1
