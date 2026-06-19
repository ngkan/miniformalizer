from __future__ import annotations

import asyncio
import os

import pytest

from miniformalizer.agent_sdk import model_registry as mr
from miniformalizer.agent_sdk.config import get_config
from miniformalizer.agent_sdk.events import (
    StopChunk,
    TextDeltaChunk,
    UsageChunk,
)
from miniformalizer.agent_sdk.llm import (
    LLMBackend,
    LLMResponse,
    LlmClientAdapter,
    LoadBalancedBackend,
)

class _SleepyBackend(LLMBackend):


    def __init__(self, name: str, *, delay: float = 0.02) -> None:
        self.name = name
        self.delay = delay
        self.stream_calls = 0
        self.complete_calls = 0

    @property
    def model(self) -> str:
        return self.name

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        self.complete_calls += 1
        await asyncio.sleep(self.delay)
        return LLMResponse(
            message={"role": "assistant", "content": self.name},
            usage=UsageChunk(),
        )

    async def stream(self, messages, tools=None, **kwargs):
        self.stream_calls += 1
        await asyncio.sleep(self.delay)
        yield TextDeltaChunk(text=self.name)
        yield UsageChunk()
        yield StopChunk(reason="stop")

def _load_alias(alias: str, spec: dict) -> None:

    get_config()._ingest_models_raw({"models": {alias: spec}})

@pytest.fixture(autouse=True)
def _no_quick_override(monkeypatch):

    monkeypatch.delenv("MINI_FORMALIZER_BASE_URL", raising=False)
    monkeypatch.delenv("MINI_FORMALIZER_API_KEY", raising=False)
    monkeypatch.setenv("SMOKE_LB_KEY", "alias-key")

def test_single_endpoint_alias_yields_one_endpoint() -> None:
    _load_alias(
        "smoke_lb_single",
        {
            "api_provider": "custom",
            "model_name": "m-single",
            "base_url": "http://localhost:39000/v1",
            "api_key_env": "SMOKE_LB_KEY",
        },
    )
    eps = mr.get_endpoint_kwargs_list("smoke_lb_single")
    assert len(eps) == 1
    assert eps[0]["base_url"] == "http://localhost:39000/v1"
    assert eps[0]["model"] == "m-single"

def test_endpoints_override_alias_defaults() -> None:
    _load_alias(
        "smoke_lb_multi",
        {
            "api_provider": "custom",
            "model_name": "m-default",
            "api_key_env": "SMOKE_LB_KEY",
            "endpoints": [
                {"base_url": "http://localhost:39001/v1"},
                {
                    "base_url": "http://localhost:39002/v1",
                    "model_name": "m-override",
                    "api_key": "endpoint-literal-key",
                },
            ],
        },
    )
    eps = mr.get_endpoint_kwargs_list("smoke_lb_multi")
    assert len(eps) == 2

    assert eps[0]["base_url"] == "http://localhost:39001/v1"
    assert eps[0]["model"] == "m-default"
    assert eps[0]["api_key_env"] == "SMOKE_LB_KEY"

    assert eps[1]["base_url"] == "http://localhost:39002/v1"
    assert eps[1]["model"] == "m-override"
    assert eps[1]["api_key_env"].startswith("_MF_APIKEY_")
    assert os.environ[eps[1]["api_key_env"]] == "endpoint-literal-key"

def test_extra_fields_propagate_to_every_endpoint() -> None:

    _load_alias(
        "smoke_lb_extra",
        {
            "api_provider": "custom",
            "model_name": "m",
            "api_key_env": "SMOKE_LB_KEY",
            "extra_body": {"chat_template_kwargs": {"thinking": True}},
            "endpoints": [
                {"base_url": "http://localhost:39003/v1"},
                {"base_url": "http://localhost:39004/v1"},
            ],
        },
    )
    eps = mr.get_endpoint_kwargs_list("smoke_lb_extra")
    assert len(eps) == 2
    for ep in eps:
        assert ep["extra_body"] == {"chat_template_kwargs": {"thinking": True}}

def test_build_llm_single_endpoint_is_plain_adapter() -> None:
    _load_alias(
        "smoke_lb_build_single",
        {
            "api_provider": "custom",
            "model_name": "m",
            "base_url": "http://localhost:39005/v1",
            "api_key_env": "SMOKE_LB_KEY",
        },
    )
    backend = mr.build_llm("smoke_lb_build_single")
    assert isinstance(backend, LlmClientAdapter)
    assert not isinstance(backend, LoadBalancedBackend)

def test_build_llm_multi_endpoint_is_load_balanced() -> None:
    _load_alias(
        "smoke_lb_build_multi",
        {
            "api_provider": "custom",
            "model_name": "m",
            "api_key_env": "SMOKE_LB_KEY",
            "endpoints": [
                {"base_url": "http://localhost:39006/v1"},
                {"base_url": "http://localhost:39007/v1"},
            ],
        },
    )
    backend = mr.build_llm("smoke_lb_build_multi")
    assert isinstance(backend, LoadBalancedBackend)
    assert len(backend._backends) == 2

    base_urls = {b._client.base_url for b in backend._backends}
    assert base_urls == {"http://localhost:39006/v1", "http://localhost:39007/v1"}

def test_quick_override_collapses_to_single_endpoint(monkeypatch) -> None:
    _load_alias(
        "smoke_lb_quick",
        {
            "api_provider": "custom",
            "model_name": "m",
            "api_key_env": "SMOKE_LB_KEY",
            "endpoints": [
                {"base_url": "http://localhost:39008/v1"},
                {"base_url": "http://localhost:39009/v1"},
            ],
        },
    )
    monkeypatch.setenv("MINI_FORMALIZER_BASE_URL", "http://localhost:40000/v1")
    eps = mr.get_endpoint_kwargs_list("smoke_lb_quick")
    assert len(eps) == 1
    assert eps[0]["base_url"] == "http://localhost:40000/v1"
    assert isinstance(mr.build_llm("smoke_lb_quick"), LlmClientAdapter)

def test_requires_at_least_one_backend() -> None:
    with pytest.raises(ValueError):
        LoadBalancedBackend([])

def test_model_reports_first_endpoint() -> None:
    lb = LoadBalancedBackend([_SleepyBackend("a"), _SleepyBackend("b")])
    assert lb.model == "a"

async def _run_even_spread() -> None:
    a, b = _SleepyBackend("a"), _SleepyBackend("b")
    lb = LoadBalancedBackend([a, b])

    async def consume() -> str:
        out = []
        async for chunk in lb.stream([{"role": "user", "content": "hi"}]):
            if isinstance(chunk, TextDeltaChunk):
                out.append(chunk.text)
        return "".join(out)

    results = await asyncio.gather(*[consume() for _ in range(6)])

    assert lb._dispatched == [3, 3], lb._dispatched
    assert lb._active == [0, 0], lb._active
    assert a.stream_calls == 3 and b.stream_calls == 3
    assert sorted(results) == ["a", "a", "a", "b", "b", "b"]
    assert lb.stats() == [(0, 3), (0, 3)]

def test_even_spread_under_concurrency() -> None:
    asyncio.run(_run_even_spread())

async def _run_complete_routes_and_balances() -> None:
    a, b = _SleepyBackend("a"), _SleepyBackend("b")
    lb = LoadBalancedBackend([a, b])

    results = await asyncio.gather(
        *[lb.complete([{"role": "user", "content": "hi"}]) for _ in range(4)]
    )
    assert lb._dispatched == [2, 2], lb._dispatched
    assert lb._active == [0, 0], lb._active
    assert {r.message["content"] for r in results} == {"a", "b"}

def test_complete_routes_and_balances() -> None:
    asyncio.run(_run_complete_routes_and_balances())

async def _run_generator_exit_decrements() -> None:
    backend = _SleepyBackend("a")
    lb = LoadBalancedBackend([backend])

    agen = lb.stream([{"role": "user", "content": "hi"}])
    async for _ in agen:
        break
    await agen.aclose()

    assert lb._active == [0], lb._active
    assert lb._dispatched == [1], lb._dispatched

def test_generator_exit_decrements_active() -> None:
    asyncio.run(_run_generator_exit_decrements())

async def _run_least_active_prefers_idle() -> None:

    a = _SleepyBackend("a", delay=0.2)
    b = _SleepyBackend("b", delay=0.0)
    lb = LoadBalancedBackend([a, b])

    async def consume() -> None:
        async for _ in lb.stream([{"role": "user", "content": "hi"}]):
            pass

    long = asyncio.create_task(consume())
    await asyncio.sleep(0.02)
    await consume()
    await long

    assert a.stream_calls == 1
    assert b.stream_calls == 1
    assert lb._active == [0, 0]

def test_least_active_prefers_idle_endpoint() -> None:
    asyncio.run(_run_least_active_prefers_idle())

if __name__ == "__main__":

    os.environ.pop("MINI_FORMALIZER_BASE_URL", None)
    os.environ.pop("MINI_FORMALIZER_API_KEY", None)
    os.environ.setdefault("SMOKE_LB_KEY", "alias-key")

    test_single_endpoint_alias_yields_one_endpoint()
    test_endpoints_override_alias_defaults()
    test_extra_fields_propagate_to_every_endpoint()
    test_build_llm_single_endpoint_is_plain_adapter()
    test_build_llm_multi_endpoint_is_load_balanced()
    test_requires_at_least_one_backend()
    test_model_reports_first_endpoint()
    test_even_spread_under_concurrency()
    test_complete_routes_and_balances()
    test_generator_exit_decrements_active()
    test_least_active_prefers_idle_endpoint()
    print("ok")
