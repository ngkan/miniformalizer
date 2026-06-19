from __future__ import annotations

from pathlib import Path

from miniformalizer.autoformalization.harnesses.blueprint_architect import agents

class _DummyLLM:
    model = "dummy"

def test_blueprint_role_agents_use_bounded_budgets(
    tmp_path: Path,
    monkeypatch,
) -> None:
    target = tmp_path / "Target.lean"
    target.write_text("theorem t : True := by trivial\n")
    monkeypatch.setattr(agents, "build_llm", lambda _model: _DummyLLM())
    monkeypatch.setattr(agents, "get_agent_model", lambda _name: "dummy")

    gen = agents.build_blueprint_generator(project_path=tmp_path, target_file=target)
    prover = agents.build_node_prover(project_dir=tmp_path, module_file=target)
    refiner = agents.build_blueprint_refiner(project_path=tmp_path, target_file=target)

    assert (gen.max_iterations, gen.max_tool_calls) == (
        agents._GENERATOR_BUDGET["max_iterations"],
        agents._GENERATOR_BUDGET["max_tool_calls"],
    )
    assert (prover.max_iterations, prover.max_tool_calls) == (
        agents._NODE_PROVER_BUDGET["max_iterations"],
        agents._NODE_PROVER_BUDGET["max_tool_calls"],
    )
    assert (refiner.max_iterations, refiner.max_tool_calls) == (
        agents._REFINER_BUDGET["max_iterations"],
        agents._REFINER_BUDGET["max_tool_calls"],
    )

    for agent, budget in (
        (gen, agents._GENERATOR_BUDGET),
        (prover, agents._NODE_PROVER_BUDGET),
        (refiner, agents._REFINER_BUDGET),
    ):
        assert agent.max_context_tokens == budget["max_context_tokens"]
        assert agent.max_context_tokens > 0
