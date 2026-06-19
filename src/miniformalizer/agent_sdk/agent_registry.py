from __future__ import annotations

from miniformalizer.agent_sdk.config import get_config

_CONFIG = get_config()

_AGENT_MODEL_ALIASES = _CONFIG.agents

DEFAULT_MODEL_ALIAS = _CONFIG.default_alias

def get_agent_model(agent_name: str) -> str:


    if agent_name in _AGENT_MODEL_ALIASES:
        return _AGENT_MODEL_ALIASES[agent_name]
    if "." in agent_name:
        bare = agent_name.split(".", 1)[1]
        if bare in _AGENT_MODEL_ALIASES:
            return _AGENT_MODEL_ALIASES[bare]
    return DEFAULT_MODEL_ALIAS
