from __future__ import annotations

import pytest

from miniformalizer.agent_sdk import agent_registry as ar
from miniformalizer.agent_sdk.config import Config

@pytest.fixture(autouse=True)
def _isolated_registry(monkeypatch):

    monkeypatch.setattr(ar, "_AGENT_MODEL_ALIASES", {}, raising=True)
    monkeypatch.setattr(ar, "DEFAULT_MODEL_ALIAS", "the-default", raising=True)
    yield

def test_exact_plain_key() -> None:
    ar._AGENT_MODEL_ALIASES["prover"] = "model-p"
    assert ar.get_agent_model("prover") == "model-p"

def test_exact_namespaced_key() -> None:
    ar._AGENT_MODEL_ALIASES["m2f.error_fixer"] = "model-m2f"
    assert ar.get_agent_model("m2f.error_fixer") == "model-m2f"

def test_namespaced_falls_back_to_bare_name() -> None:
    ar._AGENT_MODEL_ALIASES["error_fixer"] = "model-bare"

    assert ar.get_agent_model("assemble.error_fixer") == "model-bare"

def test_namespaced_key_wins_over_bare() -> None:
    ar._AGENT_MODEL_ALIASES["error_fixer"] = "model-bare"
    ar._AGENT_MODEL_ALIASES["m2f.error_fixer"] = "model-namespaced"
    assert ar.get_agent_model("m2f.error_fixer") == "model-namespaced"

def test_unknown_falls_back_to_default() -> None:
    assert ar.get_agent_model("nobody") == "the-default"
    assert ar.get_agent_model("harness.nobody") == "the-default"

def test_ingest_reads_agents_key_only() -> None:
    cfg = Config()
    cfg._ingest_agents_raw(
        {
            "default_alias": "ignored-here",
            "models": {"foo": {"api_provider": "openai", "model_name": "foo"}},
            "agents": {"prover": "model-p", "m2f.error_fixer": "model-m2f"},
        }
    )
    assert cfg.agents == {"prover": "model-p", "m2f.error_fixer": "model-m2f"}

    assert cfg.models == {}

def test_ingest_empty_is_noop() -> None:
    cfg = Config()
    cfg._ingest_agents_raw({})
    assert cfg.agents == {}

def test_ingest_rejects_non_string_alias() -> None:
    cfg = Config()
    with pytest.raises(ValueError):
        cfg._ingest_agents_raw({"agents": {"prover": 123}})

if __name__ == "__main__":

    ar._AGENT_MODEL_ALIASES = {}
    ar.DEFAULT_MODEL_ALIAS = "the-default"
    test_exact_plain_key()
    ar._AGENT_MODEL_ALIASES.clear()
    test_exact_namespaced_key()
    ar._AGENT_MODEL_ALIASES.clear()
    test_namespaced_falls_back_to_bare_name()
    ar._AGENT_MODEL_ALIASES.clear()
    test_namespaced_key_wins_over_bare()
    ar._AGENT_MODEL_ALIASES.clear()
    test_unknown_falls_back_to_default()
    ar._AGENT_MODEL_ALIASES.clear()
    test_ingest_reads_agents_key_only()
    test_ingest_empty_is_noop()
    test_ingest_rejects_non_string_alias()
    print("ok")
