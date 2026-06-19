from __future__ import annotations

from typing import Any

from miniformalizer.agent_sdk.config import (
    _ClientKwargs,
    get_config,
)

_CONFIG = get_config()

_MODEL_SPECS = _CONFIG.models

DEFAULT_MODEL_ALIAS: str = _CONFIG.default_alias

def _adapter_from_kwargs(kwargs: _ClientKwargs) -> "LLMBackend":

    from miniformalizer.agent_sdk.llm import LlmClientAdapter
    from miniformalizer.agent_sdk.llm_client import LlmClient

    use_non_streamming = bool(kwargs.get("_use_non_streamming", False))
    client = LlmClient(**{k: v for k, v in kwargs.items() if not k.startswith("_")})
    return LlmClientAdapter(client, use_non_streamming=use_non_streamming)

def build_client(alias: str | None = None, **override_kwargs: Any) -> "LlmClient":

    from miniformalizer.agent_sdk.llm_client import LlmClient

    cfg = get_config()
    kwargs = cfg.client_kwargs(alias)
    kwargs.update(override_kwargs)
    return LlmClient(**{k: v for k, v in kwargs.items() if not k.startswith("_")})

def build_llm(alias: str | None = None, **override_kwargs: Any) -> "LLMBackend":

    from miniformalizer.agent_sdk.llm import LoadBalancedBackend

    cfg = get_config()
    endpoints = cfg.endpoint_kwargs_list(alias)
    adapters = []
    for ep in endpoints:
        ep = dict(ep)
        ep.update(override_kwargs)
        adapters.append(_adapter_from_kwargs(ep))

    if len(adapters) == 1:
        return adapters[0]
    return LoadBalancedBackend(adapters)

def get_endpoint_kwargs_list(alias: str | None = None) -> list[_ClientKwargs]:

    return get_config().endpoint_kwargs_list(alias)

def get_client_kwargs(alias: str | None = None) -> _ClientKwargs:

    return get_config().client_kwargs(alias)

def available_models() -> list[str]:

    return get_config().available()

def register_model(alias: str, spec: _ClientKwargs) -> None:

    _MODEL_SPECS[alias] = spec
