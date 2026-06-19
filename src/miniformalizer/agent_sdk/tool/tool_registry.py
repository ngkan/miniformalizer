from __future__ import annotations

import inspect
import json
import typing as t

from loguru import logger

from .tool import Tool

_TOOL_CONTEXT_PARAM = "tool_context"

_PRIMITIVE_SCHEMA: dict[t.Any, dict] = {
    str: {"type": "string"},
    int: {"type": "integer"},
    float: {"type": "number"},
    bool: {"type": "boolean"},
}

def _annotation_to_schema(ann: t.Any) -> dict:
    if ann in _PRIMITIVE_SCHEMA:
        return dict(_PRIMITIVE_SCHEMA[ann])
    origin = t.get_origin(ann)
    args = t.get_args(ann)
    if origin in (list, t.List):
        item = args[0] if args else str
        return {"type": "array", "items": _annotation_to_schema(item)}
    if origin is t.Union:
        non_none = [a for a in args if a is not type(None)]
        if len(non_none) == 1:
            return _annotation_to_schema(non_none[0])
    if origin in (dict, t.Dict):
        return {"type": "object"}
    return {"type": "string"}

def make_tool(fn: t.Callable[..., t.Any]) -> Tool:

    sig = inspect.signature(fn)

    try:
        hints = t.get_type_hints(fn)
    except TypeError:
        call = getattr(fn, "__call__", None)
        hints = t.get_type_hints(call) if call is not None else {}
    properties: dict[str, dict] = {}
    required: list[str] = []
    injects_context = False

    for pname, param in sig.parameters.items():
        if pname == _TOOL_CONTEXT_PARAM:
            injects_context = True
            continue
        ann = hints.get(pname, str)
        prop = _annotation_to_schema(ann)

        doc_desc = _parse_param_doc(fn.__doc__ or "", pname)
        if doc_desc:
            prop["description"] = doc_desc
        properties[pname] = prop
        if param.default is inspect.Parameter.empty:
            required.append(pname)

    description = _full_docstring(fn.__doc__ or "")
    schema = {
        "type": "function",
        "function": {
            "name": fn.__name__,
            "description": description,
            "parameters": {
                "type": "object",
                "properties": properties,
                "required": required,
            },
        },
    }
    return Tool(
        name=fn.__name__,
        description=description,
        schema=schema,
        fn=fn,
        _injects_context=injects_context,
    )

class ToolRegistry:


    def __init__(self, tools: t.Iterable[t.Callable | Tool]) -> None:
        self._tools: dict[str, Tool] = {}
        for x in tools:
            tool = x if isinstance(x, Tool) else make_tool(x)
            self._tools[tool.name] = tool

    @property
    def schemas(self) -> list[dict]:

        return [t.schema for t in self._tools.values()]

    def get(self, name: str) -> Tool | None:
        return self._tools.get(name)

    def __len__(self) -> int:
        return len(self._tools)

    def __iter__(self) -> t.Iterator[Tool]:
        return iter(self._tools.values())

    def __contains__(self, name: object) -> bool:
        return name in self._tools

    async def dispatch(
        self,
        name: str,
        raw_arguments: str | dict,
        context: t.Any = None,
    ) -> tuple[str, bool]:

        tool = self._tools.get(name)
        if tool is None:
            logger.warning("tool not found in registry | tool={}", name)
            return f"Tool {name!r} not found", True
        try:
            args = (
                json.loads(raw_arguments)
                if isinstance(raw_arguments, str)
                else raw_arguments
            )
        except json.JSONDecodeError as e:
            logger.error("invalid JSON tool arguments | tool={} err={}", name, e)
            return f"Invalid JSON arguments: {e}", True
        try:
            result = await tool.run(args, context)
        except Exception as e:
            logger.error(
                "tool execution failed | tool={} exc={}: {}",
                name, type(e).__name__, e,
            )
            return f"{type(e).__name__}: {e}", True
        if not isinstance(result, str):
            try:
                result = json.dumps(result, default=str)
            except Exception:
                logger.warning("tool result serialization failed | tool={}", name)
                result = str(result)
        return result, False

def _first_paragraph(doc: str) -> str:

    lines = inspect.cleandoc(doc).split("\n\n")
    return lines[0].replace("\n", " ").strip() if lines else ""

def _full_docstring(doc: str) -> str:

    return inspect.cleandoc(doc).strip()

def _parse_param_doc(doc: str, param: str) -> str:

    in_args = False
    indent_args = 0
    for line in doc.splitlines():
        stripped = line.lstrip()
        if stripped.startswith("Args:"):
            in_args = True
            indent_args = len(line) - len(stripped)
            continue
        if in_args:
            cur_indent = len(line) - len(line.lstrip()) if line.strip() else 999

            if line.strip() and cur_indent <= indent_args and not stripped.startswith(param):
                break
            if stripped.startswith(f"{param}:"):
                return stripped[len(param) + 1:].strip()
    return ""
