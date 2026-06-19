from __future__ import annotations

import os
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

_ClientKwargs = dict[str, Any]

_KNOWN_MODEL_FIELDS = frozenset(
    {
        "api_provider",
        "model_name",
        "base_url",
        "api_key",
        "api_key_env",
        "use_non_streamming",
        "endpoints",
    }
)

@dataclass
class ModelSpec:


    api_provider: str
    model_name: str
    base_url: str | None = None
    api_key: str | None = None
    api_key_env: str | None = None
    use_non_streamming: bool = False
    extra_body: dict[str, Any] | None = None
    endpoints: list[dict[str, Any]] | None = None

@dataclass
class PipelineConfig:


    tex: str | None = None
    out: str = "output/"
    max_iterations: int = 12
    skip_prove: bool = False

@dataclass
class MiniformalizerConfig:


    default_alias: str = "deepseek-v4-flash"
    models: dict[str, ModelSpec] = field(default_factory=dict)
    agents: dict[str, str] = field(default_factory=dict)
    pipeline: PipelineConfig = field(default_factory=PipelineConfig)

def _find_dotenv() -> Path | None:
    for parent in [Path.cwd(), *Path.cwd().parents]:
        if (candidate := parent / ".env").exists():
            return candidate
    return None

def _find_hydra_config_dir() -> Path | None:

    for parent in [Path.cwd(), *Path.cwd().parents]:
        if (candidate := parent / "configs" / "config.yaml").exists():
            return candidate.parent
    return None

def _parse_model_spec(
    alias: str,
    api_provider: str,
    model_name: str,
    base_url: str | None,
    api_key: str | None,
    api_key_env: str | None,
    use_non_streamming: bool,
    extra: dict[str, Any],
) -> _ClientKwargs:

    spec: _ClientKwargs = {"api": api_provider, "model": model_name, **extra}
    if base_url:
        spec["base_url"] = base_url
    if api_key_env:
        spec["api_key_env"] = api_key_env
    elif api_key:
        env_name = f"_MF_APIKEY_{alias.upper().replace('-', '_').replace('.', '_')}"
        os.environ.setdefault(env_name, api_key)
        spec["api_key_env"] = env_name
    if use_non_streamming:
        spec["_use_non_streamming"] = True
    return spec

@dataclass
class Config:


    models: dict[str, _ClientKwargs] = field(default_factory=dict)
    agents: dict[str, str] = field(default_factory=dict)
    _default_from_file: str | None = field(default=None, repr=False)

    @property
    def default_alias(self) -> str:

        return (
            os.environ.get("MINI_FORMALIZER_MODEL")
            or self._default_from_file
            or "gpt-4o"
        )

    def _ingest_models_raw(self, raw: dict[str, Any]) -> None:

        for alias, value in (raw.get("models") or {}).items():
            if not isinstance(value, dict):
                continue
            if "api_provider" not in value or "model_name" not in value:
                continue
            extra = {k: v for k, v in value.items() if k not in _KNOWN_MODEL_FIELDS}

            def _spec_from(
                overrides: dict[str, Any], idx: int = 0
            ) -> _ClientKwargs:

                if "api_key" in overrides or "api_key_env" in overrides:
                    api_key = overrides.get("api_key")
                    api_key_env = overrides.get("api_key_env")
                else:
                    api_key = value.get("api_key")
                    api_key_env = value.get("api_key_env")
                return _parse_model_spec(
                    alias=alias if idx == 0 else f"{alias}#{idx}",
                    api_provider=str(value["api_provider"]),
                    model_name=str(overrides.get("model_name", value["model_name"])),
                    base_url=overrides.get("base_url", value.get("base_url")),
                    api_key=api_key,
                    api_key_env=api_key_env,
                    use_non_streamming=bool(value.get("use_non_streamming", False)),
                    extra=extra,
                )

            endpoints_raw = value.get("endpoints")
            if isinstance(endpoints_raw, list) and endpoints_raw:
                endpoint_specs = [
                    _spec_from(ep if isinstance(ep, dict) else {}, idx=i + 1)
                    for i, ep in enumerate(endpoints_raw)
                ]
            else:
                endpoint_specs = [_spec_from({})]

            spec = dict(endpoint_specs[0])
            spec["_endpoints"] = endpoint_specs
            self.models[alias] = spec

    def _ingest_agents_raw(self, raw: dict[str, Any]) -> None:

        for agent_name, agent_alias in (raw.get("agents") or {}).items():
            if not isinstance(agent_alias, str):
                raise ValueError(
                    f"agent entry '{agent_name}' must be a model alias"
                    f" string, got {agent_alias!r}"
                )
            self.agents[agent_name] = agent_alias

    @classmethod
    def from_omegaconf(cls, cfg: Any) -> "Config":

        from omegaconf import OmegaConf

        dic = OmegaConf.to_container(cfg, resolve=True)
        config = cls()
        config._default_from_file = dic.get("default_alias")
        config._ingest_models_raw({"models": dic.get("models") or {}})
        config._ingest_agents_raw({"agents": dic.get("agents") or {}})
        return config

    def client_kwargs(self, alias: str | None = None) -> _ClientKwargs:

        alias = alias or self.default_alias

        quick_base_url = os.environ.get("MINI_FORMALIZER_BASE_URL")
        quick_api_key = os.environ.get("MINI_FORMALIZER_API_KEY")

        if alias not in self.models:
            if not quick_base_url:
                raise KeyError(
                    f"Unknown model alias '{alias}'. Known: {sorted(self.models)}"
                )

            spec: _ClientKwargs = {"api": "custom", "model": alias}
            if quick_base_url:
                spec["base_url"] = quick_base_url
            if quick_api_key:
                spec["api_key_env"] = "MINI_FORMALIZER_API_KEY"
            self.models[alias] = spec
            return dict(spec)

        spec = dict(self.models[alias])
        if quick_base_url:
            spec["base_url"] = quick_base_url
            spec["api"] = "custom"
        if quick_api_key:
            spec["api_key_env"] = "MINI_FORMALIZER_API_KEY"
        return spec

    def endpoint_kwargs_list(self, alias: str | None = None) -> list[_ClientKwargs]:

        alias = alias or self.default_alias
        quick_base_url = os.environ.get("MINI_FORMALIZER_BASE_URL")

        primary = self.client_kwargs(alias)
        if quick_base_url:
            return [primary]

        spec = self.models.get(alias)
        endpoints = (spec or {}).get("_endpoints")
        if not endpoints:
            return [primary]
        return [dict(ep) for ep in endpoints]

    def available(self) -> list[str]:

        return sorted(self.models)

_CONFIG: Config | None = None

def get_config(*, hydra_overrides: list[str] | None = None) -> Config:

    global _CONFIG

    if hydra_overrides is not None:
        return _compose_from_hydra(hydra_overrides)

    if _CONFIG is None:
        _CONFIG = _compose_from_hydra([])
    return _CONFIG

def _compose_from_hydra(overrides: list[str]) -> Config:

    global _CONFIG

    _load_dotenv_once()

    cfg_dir = _find_hydra_config_dir()
    if cfg_dir is None:

        for ov in overrides:
            key, _, val = ov.partition("=")
            if key == "default_alias" and val:
                os.environ["MINI_FORMALIZER_MODEL"] = val
        new_config = Config()
    else:
        from hydra import compose, initialize_config_dir
        from hydra.core.global_hydra import GlobalHydra

        GlobalHydra.instance().clear()

        with initialize_config_dir(config_dir=str(cfg_dir), version_base=None):
            hydra_cfg = compose(config_name="config", overrides=overrides)
            new_config = Config.from_omegaconf(hydra_cfg)

    if _CONFIG is None:
        _CONFIG = new_config
    else:

        _CONFIG.models.clear()
        _CONFIG.models.update(new_config.models)
        _CONFIG.agents.clear()
        _CONFIG.agents.update(new_config.agents)
        _CONFIG._default_from_file = new_config._default_from_file
    return _CONFIG

def _load_dotenv_once() -> None:
    try:
        from dotenv import load_dotenv

        load_dotenv(_find_dotenv(), override=False)
    except ImportError:
        pass

def reset() -> None:

    global _CONFIG
    _CONFIG = None
