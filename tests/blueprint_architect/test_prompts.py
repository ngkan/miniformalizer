from __future__ import annotations

from miniformalizer.autoformalization.harnesses.blueprint_architect import prompts

def test_role_prompts_have_dedicated_tools_section() -> None:
    role_prompts = {
        "generator": (prompts.GENERATOR, "## Workflow"),
        "annotator": (prompts.ANNOTATOR, "## Workflow"),
        "node_prover": (prompts.NODE_PROVER, "## Workflow"),
        "refiner": (prompts.REFINER, "## Rules"),
    }

    for text, next_section in role_prompts.values():
        assert text.count("## Tools") == 1
        assert "## Checking your Lean" not in text
        assert text.index("## Tools") < text.index(next_section)
        assert "`lean_check_snippet`" in text
        assert "`lean_compile`" in text
        assert ".lake/packages" in text
