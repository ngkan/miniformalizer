from __future__ import annotations

import json
import urllib.parse
import urllib.request

_USER_AGENT = "mini-formalizer/0.1"

def _http_get_json(url: str, timeout: float = 10.0):

    req = urllib.request.Request(url, headers={"User-Agent": _USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read())

def search_loogle(query: str) -> str:

    url = f"https://loogle.lean-lang.org/json?q={urllib.parse.quote(query)}"
    try:
        data = _http_get_json(url)
        hits = data.get("hits") or []
        if not hits:
            error = data.get("error", "")
            return f"No results.{' ' + error if error else ''}"
        return "\n".join(f"{h.get('name', '?')} : {h.get('type', '')}" for h in hits[:10])
    except Exception as e:
        return f"Loogle error: {e}"

def search_leansearch(query: str) -> str:

    url = f"https://leansearch.net/api/search?query={urllib.parse.quote(query)}&num_results=10"
    try:
        data = _http_get_json(url)
        results = data if isinstance(data, list) else data.get("results", [])
        if not results:
            return "No results."
        lines = []
        for r in results[:10]:
            name = r.get("name") or r.get("formal_name") or "?"
            doc = r.get("docstring") or r.get("doc") or ""
            lines.append(f"{name}: {doc}" if doc else name)
        return "\n".join(lines)
    except Exception as e:
        return f"LeanSearch error: {e}"

async def search_lean_explorer(
    query: str,
    limit: int = 10,
    packages: list[str] | None = None,
) -> str:

    if packages is None:
        packages = ["Mathlib"]
    try:
        from lean_explore.api import ApiClient

        client = ApiClient()
        response = await client.search(query=query, limit=limit, packages=packages)
        if not response.results:
            return "No results."
        lines = []
        for r in response.results:
            doc = r.docstring or (r.informalization.splitlines()[0] if r.informalization else "")
            source_first = r.source_text.splitlines()[0] if r.source_text else ""
            entry = f"{r.name} [{r.module}]"
            if doc:
                entry += f"\n  {doc}"
            if source_first:
                entry += f"\n  {source_first}"
            if r.source_link:
                entry += f"\n  {r.source_link}"
            lines.append(entry)
        return "\n\n".join(lines)
    except ModuleNotFoundError as e:
        if e.name == "lean_explore":
            return (
                "LeanExplore unavailable: Python package `lean_explore` is not "
                "installed in this environment. Use `lean_leansearch`, "
                "`lean_local_search`, or `search_leansearch` instead."
            )
        return f"LeanExplore error: {e}"
    except Exception as e:
        return f"LeanExplore error: {e}"
