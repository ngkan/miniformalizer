from __future__ import annotations

import sys
import time
from pathlib import Path

from rich.console import Console
from rich.markup import escape
from rich.panel import Panel
from rich.rule import Rule
from rich.table import Table

from .agent import BaseAgent
from .session import Session
from .events import (
    AssistantMessage,
    Final,
    IterationStart,
    ReasoningDeltaChunk,
    TextDeltaChunk,
    ToolCall,
    ToolResult,
    Usage,
)

from loguru import logger

console = Console(highlight=False)

def _author_style(author: str | None, agent_name: str) -> tuple[str, str]:
    if not author:
        return "system", "dim"
    if author == agent_name:
        return author, "bold yellow"
    return author, "bold cyan"

async def run_agent(
    agent: BaseAgent,
    prompt: str,
    *,
    verbose: bool = True,
    session: Session | None = None,
    log_dir: Path | None = None,
) -> str:

    reply = ""
    current_author: str | None = None
    total_input = 0
    total_output = 0
    last_in = 0
    last_out = 0
    total_tool_calls = 0

    text_streamed = False

    _partial_line = False
    _last_was_reasoning = False

    def _print_token_status(author: str = "", ctx: int = 0) -> None:
        nonlocal _partial_line
        total = total_input + total_output
        prefix = "\n" if _partial_line else ""
        author_part = f" [{author}]" if author else ""
        ctx_part = f" ctx={ctx:,}" if ctx else ""
        sys.stderr.write(
            f"{prefix}\033[2K\r\033[38;5;208m[log]{author_part}  turns={agent.total_turns:,}  "
            f"[tokens] total={total:,} total_in={total_input:,} total_out={total_output:,} ctx={ctx:,}  "
            f"[tools] calls={total_tool_calls:,} fails={agent.total_tool_failures:,}\033[0m\n"
        )
        sys.stderr.flush()
        _partial_line = False

    def _switch_author(author: str) -> None:
        nonlocal current_author
        if author != current_author:
            current_author = author
            label, color = _author_style(author, agent.name)
            console.print()
            console.print(Rule(f"[{color}]{escape(label)}[/{color}]", style=color))

    if verbose:
        console.print("[yellow]Connecting to inference server...[/yellow]")

    _old_observer = None
    _old_req_log_dir: str | None = None
    _old_req_meta: tuple | None = None
    _old_req_enabled: bool | None = None
    if log_dir is not None:
        from .observers import CompositeObserver, JsonlObserver
        from miniformalizer.agent_sdk.llm_client import _call_dumper as _rl

        ts_str = time.strftime("%Y%m%dT%H%M%S")
        log_path = Path(log_dir) / "logs" / "agents" / f"{ts_str}_{agent.name}.jsonl"
        new_obs = JsonlObserver(log_path)
        _old_observer = getattr(agent, "observer", None)
        agent.observer = CompositeObserver(_old_observer, new_obs) if _old_observer else new_obs

        _old_req_log_dir = _rl.log_dir
        _old_req_meta = (_rl.comp_name, _rl.solver_name, _rl.batch_idx_to_problem_idx)

        _old_req_enabled = _rl.enabled
        _rl.enabled = True
        _rl.log_dir = str(Path(log_dir) / "logs" / "requests")
        _rl.set_metadata(
            comp_name=Path(log_dir).name,
            solver_name=agent.name,
            batch_idx_to_problem_idx={},
        )

    iter_events = agent.stream(prompt, session=session)

    try:
        async for event in iter_events:
            if isinstance(event, Usage):
                last_in = event.prompt_tokens
                last_out = event.completion_tokens
                total_input += last_in
                total_output += last_out
                if verbose:
                    _print_token_status(event.author, last_in)
                continue

            if isinstance(event, Final):
                reply = event.text
                logger.info("final response: {}", reply)
                continue

            if isinstance(event, ToolCall):
                total_tool_calls += 1
                _switch_author(event.author)
                args_str = ", ".join(f"{k}={v!r}" for k, v in event.arguments.items())
                console.print(
                    Panel(
                        f"[dim]{escape(args_str)}[/dim]",
                        title=f"[bold green]⚙ tool-call · {escape(event.name)}[/bold green]",
                        border_style="green",
                        expand=False,
                    )
                )
            elif isinstance(event, ToolResult):
                _switch_author(event.author)
                resp_str = str(event.response)
                preview = resp_str[:400] + ("…" if len(resp_str) > 400 else "")
                color = "red" if event.is_error else "blue"
                console.print(
                    Panel(
                        f"[dim]{escape(preview)}[/dim]",
                        title=f"[bold {color}]↩ tool-return · {escape(event.name)}[/bold {color}]",
                        border_style=color,
                        expand=False,
                    )
                )

            if not verbose:
                continue

            if isinstance(event, IterationStart):
                _switch_author(event.author)
                continue
            elif isinstance(event, ReasoningDeltaChunk):
                _switch_author(current_author or agent.name)
                console.print(f"[dim italic]{escape(event.text)}[/dim italic]", end="")
                _partial_line = True
                _last_was_reasoning = True
            elif isinstance(event, TextDeltaChunk):
                if _last_was_reasoning:
                    console.print()
                    _last_was_reasoning = False
                _switch_author(current_author or agent.name)
                console.print(event.text, end="")
                text_streamed = True
                _partial_line = True
            elif isinstance(event, AssistantMessage):
                if _last_was_reasoning:
                    console.print()
                    _last_was_reasoning = False
                if event.text and not text_streamed:
                    _switch_author(event.author)
                    console.print(event.text)
                elif event.text:
                    console.print()
                text_streamed = False
                _partial_line = False
    finally:
        aclose = getattr(agent, "aclose", None)
        if aclose is not None:
            await aclose()
        if log_dir is not None:
            agent.observer = _old_observer
            _rl.log_dir = _old_req_log_dir
            _rl.enabled = _old_req_enabled
            if _old_req_meta[0] is None:
                _rl.comp_name = None
                _rl.solver_name = None
                _rl.batch_idx_to_problem_idx = None
            else:
                _rl.set_metadata(*_old_req_meta)

    if verbose:
        prefix = "\n" if _partial_line else ""
        sys.stderr.write(f"{prefix}\033[2K\r")
        sys.stderr.flush()
        console.print(Rule(f"[bold]Token usage · {agent.name}[/bold]"))
        reasoning = getattr(agent, "total_reasoning_tokens", 0)
        cached = getattr(agent, "total_cached_tokens", 0)
        console.print(
            f"Turns          : [bold]{agent.total_turns:,}[/bold]\n"
            f"Input tokens   : [bold]{agent.total_prompt_tokens:,}[/bold]"
            f" ([dim]{cached:,} cached[/dim])\n"
            f"Output tokens  : [bold]{agent.total_completion_tokens:,}[/bold]"
            f" ([dim]{reasoning:,} reasoning[/dim])\n"
            f"Total tokens   : [bold]{agent.total_prompt_tokens + agent.total_completion_tokens:,}[/bold]\n"
            f"Tool calls     : [bold]{agent.total_tool_calls:,}[/bold] ([red]{agent.total_tool_failures:,} failures[/red])"
        )

        breakdown = getattr(agent, "tokens_by_role_model", {}) or {}
        if breakdown:
            table = Table(title="By role × model", title_justify="left", expand=False)
            table.add_column("Role")
            table.add_column("Model")
            table.add_column("In", justify="right")
            table.add_column("Cached", justify="right")
            table.add_column("Out", justify="right")
            table.add_column("Reasoning", justify="right")
            table.add_column("Turns", justify="right")
            for (role, model), v in sorted(breakdown.items()):
                table.add_row(
                    str(role), str(model),
                    f"{v['prompt']:,}", f"{v.get('cached', 0):,}",
                    f"{v['completion']:,}",
                    f"{v['reasoning']:,}", f"{v['turns']:,}",
                )
            console.print(table)

    if log_dir is not None:
        from .observers import MLflowObserver, write_token_report
        ts_str = time.strftime("%Y%m%dT%H%M%S")
        report = Path(log_dir) / "token-usage" / f"{ts_str}_{agent.name}.json"
        src = (
            _old_observer.breakdown
            if isinstance(_old_observer, MLflowObserver)
            else getattr(agent, "tokens_by_role_model", {})
        )
        write_token_report(src, report, run_id=agent.name)
    return reply
