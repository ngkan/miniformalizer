import json
import os
from collections import OrderedDict

from loguru import logger
from openai import AsyncOpenAI

class LlmCallDumper:


    def __init__(self):
        self.log_dir = ".miniformalizer/logs/requests"
        self.comp_name = None
        self.solver_name = None
        self.batch_idx_to_problem_idx = None
        self.enabled = os.environ.get("MINIFORMALIZER_REQUEST_LOG", "").lower() in (
            "1",
            "true",
            "yes",
            "on",
        )

    def set_metadata(self, comp_name, solver_name, batch_idx_to_problem_idx):
        self.comp_name = comp_name
        self.solver_name = solver_name
        self.batch_idx_to_problem_idx = batch_idx_to_problem_idx

    def log_request(self, ts, batch_idx, request, **info):
        if not self.enabled:
            return
        if self.comp_name is None:
            problem_idx = -1
            logfile = f"{self.log_dir}/uninitialized/{ts}_idx{batch_idx}.json"
        else:
            try:
                problem_idx = self.batch_idx_to_problem_idx[batch_idx]
            except Exception:
                problem_idx = 0
            logfile = f"{self.log_dir}/{self.comp_name}/{self.solver_name}/{ts}_p{problem_idx}_idx{batch_idx}.json"
        os.makedirs(os.path.dirname(logfile), exist_ok=True)
        if os.path.exists(logfile):
            logger.warning(f"Can't log request, log file already exists: {logfile}")
            return
        data = OrderedDict(
            {
                "comp_name": self.comp_name,
                "solver_name": self.solver_name,
                "timestamp": ts,
                "problem_idx": problem_idx,
                "batch_idx": batch_idx,
                "request_info": info,
                "request": request,
            }
        )
        with open(logfile, "w") as f:
            json.dump(data, f, indent=4)

    def log_response(self, ts, batch_idx, response=None, **info):
        if not self.enabled:
            return
        if self.comp_name is None:
            logfile = f"{self.log_dir}/uninitialized/{ts}_idx{batch_idx}.json"
        else:
            try:
                problem_idx = self.batch_idx_to_problem_idx[batch_idx]
            except Exception:
                problem_idx = 0
            logfile = f"{self.log_dir}/{self.comp_name}/{self.solver_name}/{ts}_p{problem_idx}_idx{batch_idx}.json"
        if not os.path.exists(logfile):
            logger.warning(f"Can't log response, log file does not exist: {logfile}")
            return
        with open(logfile, "r") as f:
            data = json.load(f, object_pairs_hook=OrderedDict)
        data["response_info"] = info
        if response is not None:
            data["response"] = response
        with open(logfile, "w") as f:
            json.dump(data, f, indent=4)

_call_dumper = LlmCallDumper()

def _coalesce_stream_chunks(chunks: list[dict]) -> dict:

    if not chunks:
        return {}

    head = chunks[0]
    result: dict = {
        "id": head.get("id"),
        "object": "chat.completion",
        "created": head.get("created"),
        "model": head.get("model"),
        "choices": [],
        "usage": None,
    }

    choices: dict[int, dict] = {}

    for ch in chunks:
        usage = ch.get("usage")
        if usage:
            result["usage"] = usage
        for choice in ch.get("choices") or []:
            idx = choice.get("index", 0)
            acc = choices.setdefault(
                idx,
                {
                    "index": idx,
                    "message": {"role": "assistant", "content": ""},
                    "finish_reason": None,
                },
            )
            msg = acc["message"]
            delta = choice.get("delta") or {}
            if delta.get("role"):
                msg["role"] = delta["role"]
            if delta.get("content"):
                msg["content"] = (msg.get("content") or "") + delta["content"]
            if delta.get("reasoning_content"):
                msg["reasoning_content"] = (msg.get("reasoning_content") or "") + delta[
                    "reasoning_content"
                ]
            if delta.get("reasoning"):
                msg["reasoning_content"] = (msg.get("reasoning_content") or "") + delta[
                    "reasoning"
                ]
            for tc in delta.get("tool_calls") or []:
                tc_idx = tc.get("index", 0)
                tcs = msg.setdefault("tool_calls", {})
                slot = tcs.setdefault(
                    tc_idx,
                    {
                        "id": None,
                        "type": "function",
                        "function": {"name": "", "arguments": ""},
                    },
                )
                if tc.get("id"):
                    slot["id"] = tc["id"]
                if tc.get("type"):
                    slot["type"] = tc["type"]
                fn = tc.get("function") or {}
                if fn.get("name"):
                    slot["function"]["name"] = (
                        slot["function"].get("name") or ""
                    ) + fn["name"]
                if fn.get("arguments"):
                    slot["function"]["arguments"] = (
                        slot["function"].get("arguments") or ""
                    ) + fn["arguments"]
            if choice.get("finish_reason"):
                acc["finish_reason"] = choice["finish_reason"]

    for acc in choices.values():
        tcs = acc["message"].get("tool_calls")
        if isinstance(tcs, dict):
            acc["message"]["tool_calls"] = [tcs[k] for k in sorted(tcs.keys())]
        if not acc["message"].get("content"):
            acc["message"]["content"] = None
    result["choices"] = [choices[k] for k in sorted(choices.keys())]
    return result

def check_for_extra_keys(d, allowed_keys):
    for k in d.keys():
        if k not in allowed_keys:
            raise ValueError(f"Unexpected key {k} in message: {d}")

class LlmClient:


    def __init__(
        self,
        model,
        timeout=1800,
        max_tokens=None,
        api="openai",
        api_key_env=None,
        base_url=None,
        max_retries=3,
        no_system_messages=False,
        read_cost=1,
        cache_read_cost=None,
        write_cost=1,
        cache_write_cost=0,
        max_tokens_param="max_tokens",
        reasoning_effort=None,
        **kwargs,
    ):

        logger.info(
            f"Creating LlmClient: model={model}, reasoning_effort={reasoning_effort}, api={api}, base_url={base_url}"
        )

        self._kwarg_remover(api, model, kwargs)

        self.model = model
        self.kwargs = kwargs
        self.timeout = timeout
        self.no_system_messages = no_system_messages

        if max_tokens is not None:
            self.kwargs[max_tokens_param] = max_tokens
        if reasoning_effort is not None:
            self.kwargs["reasoning_effort"] = reasoning_effort

        self.max_retries = max_retries
        self.read_cost = read_cost
        self.cache_read_cost = read_cost if cache_read_cost is None else cache_read_cost
        self.write_cost = write_cost
        self.cache_write_cost = cache_write_cost

        self.api = api
        self.base_url = base_url
        self.api_key_env = api_key_env
        self.api_key = None
        self._initialize_api_keys()

    def _kwarg_remover(self, api, model, kwargs):

        for kwarg in ["top_p", "top_k", "temperature"]:
            if kwarg in kwargs and kwargs[kwarg] is None:
                del kwargs[kwarg]

    def _initialize_api_keys(self):

        if self.api == "openai":
            self.api_key = os.getenv("OPENAI_API_KEY")
        elif self.api == "deepseek":
            self.api_key = os.getenv("DEEPSEEK_API_KEY")
            self.base_url = "https://api.deepseek.com"
            self.api = "openai"
        elif self.api == "custom":
            self.api = "openai"
            self.base_url = self.base_url
            self.api_key = (
                os.getenv(self.api_key_env) if self.api_key_env is not None else "EMPTY"
            )
        else:
            raise ValueError(f"API {self.api} not supported.")

        assert self.api_key is not None, "API key not found."

    def _validate_and_prepare_query(self, query):

        query_prepared = []
        for m in query:
            query_prepared.append(m.copy())
            if m.get("role", "") == "developer" and not self.no_system_messages:
                query_prepared[-1]["role"] = "system"
            if m.get("role", "") == "user":
                check_for_extra_keys(m, ["role", "content", "tool_context"])

            if (
                m.get("role", "") == "user"
                and isinstance(m.get("content", ""), list)
                and (
                    "gemini-" in self.model
                    or "riftrunner" in self.model
                    or "gdm-eval" in self.model
                    or "grok-4" in self.model
                    or "qwen" in self.model
                    or "glm" in self.model
                    or "moonshot" in self.model
                )
            ):
                new_content = []
                for block in m["content"]:
                    if (
                        isinstance(block, dict)
                        and block.get("type", "") == "input_image"
                        and "image_url" in block
                    ):
                        inner = {"url": block["image_url"]}
                        if "grok-4" in self.model:
                            inner["detail"] = "high"
                        new_content.append({"type": "image_url", "image_url": inner})
                    elif (
                        isinstance(block, dict)
                        and block.get("type", "") == "input_text"
                        and "text" in block
                    ):
                        new_content.append({"type": "text", "text": block["text"]})
                    elif isinstance(block, dict) and block.get("type", "") in [
                        "text",
                        "image_url",
                    ]:

                        new_content.append(block)
                    else:

                        logger.warning(
                            f"Unknown content block type in user message: {block}"
                        )
                        new_content.append(block)
                query_prepared[-1]["content"] = new_content

        return query_prepared

    async def astream_query(self, query, *, tools=None):

        query = self._validate_and_prepare_query(query)
        conversation = [m.copy() for m in query]

        client = AsyncOpenAI(
            api_key=self.api_key,
            base_url=self.base_url,
            timeout=self.timeout,
            max_retries=self.max_retries,
        )
        logger.debug(
            "openai client (stream) | model={} timeout={} max_retries={}",
            self.model, self.timeout, self.max_retries,
        )

        payload = {
            "model": self.model,
            "messages": conversation,
            "stream": True,
            "stream_options": {"include_usage": True},
            **self.kwargs,
        }
        if tools:
            payload["tools"] = tools
        else:
            payload.pop("tool_choice", None)

        import time as _time

        ts = str(int(_time.time() * 1_000_000))
        _call_dumper.log_request(ts=ts, batch_idx=0, request=payload)
        accumulated: list = []
        _exc: BaseException | None = None
        stream = None
        try:
            stream = await client.chat.completions.create(**payload)
            async for event in stream:
                try:
                    accumulated.append(event.model_dump())
                except Exception:
                    pass
                yield event
        except GeneratorExit:

            if stream is not None:
                try:
                    async for event in stream:
                        try:
                            accumulated.append(event.model_dump())
                        except Exception:
                            pass
                except Exception:
                    pass
            raise
        except Exception as e:
            _exc = e
            raise
        finally:
            if _exc is not None:
                _call_dumper.log_response(
                    ts=ts, batch_idx=0, response={"exception": str(_exc)}
                )
            else:
                _call_dumper.log_response(
                    ts=ts, batch_idx=0, response=_coalesce_stream_chunks(accumulated)
                )

    async def acomplete_query(self, query, *, tools=None):

        query = self._validate_and_prepare_query(query)
        conversation = [m.copy() for m in query]

        client = AsyncOpenAI(
            api_key=self.api_key,
            base_url=self.base_url,
            timeout=self.timeout,
            max_retries=self.max_retries,
        )
        logger.debug(
            "openai client (non-stream) | model={} timeout={} max_retries={}",
            self.model, self.timeout, self.max_retries,
        )

        payload = {
            "model": self.model,
            "messages": conversation,
            **self.kwargs,
        }
        if tools:
            payload["tools"] = tools
        else:
            payload.pop("tool_choice", None)

        import time as _time

        ts = str(int(_time.time() * 1_000_000))
        _call_dumper.log_request(ts=ts, batch_idx=0, request=payload)
        try:
            result = await client.chat.completions.create(**payload)
        except Exception as e:
            logger.warning(
                "non-streaming completion failed | model={} {}: {}",
                self.model, type(e).__name__, e,
            )
            _call_dumper.log_response(
                ts=ts, batch_idx=0, response={"exception": str(e)}
            )
            raise
        _call_dumper.log_response(ts=ts, batch_idx=0, response=result.model_dump())
        return result
