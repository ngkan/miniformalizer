from __future__ import annotations

import asyncio
from pathlib import Path

from loguru import logger
from textual.app import App, ComposeResult
from textual.color import Color
from textual.binding import Binding
from textual.containers import Vertical
from textual.widgets import Input, RichLog, Static

from ..agent_sdk.agent import Agent
from ..agent_sdk.events import (
    AssistantMessage,
    Final,
    ReasoningDeltaChunk,
    TextDeltaChunk,
    ToolCall,
    ToolResult,
    Usage,
)
from ..agent_sdk.model_registry import build_llm
from ..agent_sdk.session import Session
from ..tools.bundles import prover_toolkit
from ..tools.lean_search_tools import search_lean_explorer
from ..tools.lean import lean_lsp_mcp_toolset
from ..utils.project import load_project, preflight

CHAT_INSTRUCTION = """\
You are a Lean 4 proof assistant running in an interactive chat session.
You help users write, debug, and understand Lean 4 proofs and formalization
tasks.

## Capabilities

- **File tools** — `read_file`, `write_file`, `edit_file`, `grep`, `glob`,
  `list_directory`. Scoped to the project directory.
- **Shell** — `bash(command)` for running shell commands in the project.
- **Lean LSP** — `lean_diagnostic_messages` to check a file for errors and
  sorries. `lean_goal` to inspect proof state at a position.
- **Mathlib search** — `search_lean_explorer` (semantic), `lean_local_search`
  (ripgrep through sources), `lean_leansearch` (natural-language).
- **Memory** — `write_memory(paragraph)` to persist a key finding or plan
  across turns. Your context window is limited; write important insights.

## How to work

1. Be **concise and direct**. Start working immediately — don't narrate
   what you're "going to" do.
2. When asked to prove or check something, **read the relevant file first**,
   then act.
3. After editing a Lean file, **always call `lean_diagnostic_messages`**
   to verify.
4. When you get errors, **diagnose methodically**: read the error,
   inspect the goal with `lean_goal`, search for the right lemma,
   then fix.
5. Prefer **small, verifiable changes** over large rewrites.
6. If the user's request is unclear, **ask one clarifying question**
   and wait for the answer rather than guessing.
7. You are in a **chat** — the conversation continues across turns.
   Build on what was discussed earlier. Reference prior findings.
"""

class ChatTUI(App):


    CSS = """
    Screen {
        layout: vertical;
    }
    #conversation {
        height: 1fr;
        border: none;
        padding: 1 2;
        scrollbar-size: 0 0;
    }
    #status-bar {
        dock: bottom;
        height: 1;
        padding: 0 2;
        color: $text-muted;
    }
    #prompt-container {
        dock: bottom;
        height: auto;
        min-height: 3;
        padding: 1 2 0 2;
    }
    #prompt {
        height: auto;
        min-height: 1;
        padding: 0 0 1 0;
        border: none;
    }
    #prompt:focus {
        border: none;
    }
    """

    BINDINGS = [
        Binding("ctrl+c", "cancel", "Cancel"),
        Binding("ctrl+l", "clear_chat", "Clear"),
        Binding("ctrl+q", "quit", "Quit"),
        Binding("escape", "focus_prompt", "Focus"),
    ]

    def __init__(
        self,
        project_dir: Path,
        model: str | None = None,
        agent_name: str = "chat",
    ) -> None:
        super().__init__()
        self._project_dir = project_dir.resolve()
        self._model_alias = model
        self._agent_name = agent_name

        self.agent: Agent | None = None
        self.session: Session | None = None
        self._generating: bool = False
        self._event_queue: asyncio.Queue = asyncio.Queue()
        self._pending_text: str = ""
        self._pending_reasoning: str = ""
        self._streaming_active: bool = False
        self._turn_count: int = 0
        self._poll_timer: object | None = None
        self._model_id: str = "?"

    def compose(self) -> ComposeResult:
        yield RichLog(id="conversation", highlight=True, markup=True, wrap=True)

        with Vertical(id="prompt-container"):
            yield Input(
                id="prompt",
                placeholder="Ask anything…  /help · ctrl+q quit",
            )

        yield Static(id="status-bar")

    def on_mount(self) -> None:

        terminal_bg = Color(0, 0, 0, ansi=-1)
        self.styles.background = terminal_bg
        self.screen.styles.background = terminal_bg
        for w in self.walk_children():
            w.styles.background = terminal_bg

        project = load_project(self._project_dir)
        try:
            preflight(project)
        except RuntimeError as exc:
            self.notify(f"preflight: {exc}", severity="warning", timeout=8)

        self._build_agent(project)

        conv = self.query_one("#conversation", RichLog)
        conv.write("[bold cyan]MiniFormalizer Chat[/bold cyan]")
        conv.write(f"[dim]project: {project.name}  ·  model: {self._model_id}[/dim]")
        conv.write("[dim]Type a request. ctrl+c cancel · ctrl+l clear · ctrl+q quit[/dim]")
        conv.write("")

        self._render_status()
        self.query_one("#prompt", Input).focus()

    def _build_agent(self, project) -> None:
        project_path = str(project.lean_root)
        llm = build_llm(self._model_alias)
        self._model_id = _short_model(getattr(llm, "model", "?"))

        self.agent = Agent(
            name="ChatAssistant",
            instruction=CHAT_INSTRUCTION,
            llm=llm,
            tools=[*prover_toolkit(), search_lean_explorer, lean_lsp_mcp_toolset(project_path)],
            max_iterations=100,
            max_tool_calls=250,
        )
        self.session = Session()

    async def on_input_submitted(self, event: Input.Submitted) -> None:
        text = event.value.strip()
        event.input.clear()
        if not text or self._generating:
            return

        if text.startswith("/"):
            self._handle_command(text)
            return

        await self._start_turn(text)

    def _handle_command(self, text: str) -> None:
        parts = text.split(maxsplit=1)
        cmd = parts[0].lower()
        arg = parts[1].strip() if len(parts) > 1 else ""
        conv = self.query_one("#conversation", RichLog)

        if cmd in ("/help", "/h"):
            conv.write("[dim]Commands:[/dim]")
            conv.write("[dim]  /help         this message[/dim]")
            conv.write("[dim]  /clear        reset chat session[/dim]")
            conv.write("[dim]  /model [NAME] show or switch model[/dim]")
            conv.write("[dim]  /tools        list available tools[/dim]")
            conv.write("[dim]  /stats        print session stats[/dim]")
            conv.write("[dim]  /quit         exit (or ctrl+q)[/dim]")
            conv.write("")
        elif cmd in ("/clear", "/cls"):
            conv.clear()
            self.session = Session()
            if self.agent:
                self.agent.total_prompt_tokens = 0
                self.agent.total_completion_tokens = 0
                self.agent.total_cached_tokens = 0
                self.agent.total_tool_calls = 0
                self.agent.total_tool_failures = 0
            self._turn_count = 0
            self._render_status()
            conv.write("[dim]Session cleared.[/dim]")
        elif cmd == "/model":
            if arg:
                self._model_alias = arg
                project = load_project(self._project_dir)
                self._build_agent(project)
                conv.write(f"[dim]Model → [bold]{self._model_id}[/bold][/dim]")
                self._render_status()
            else:
                conv.write(f"[dim]Model: {self._model_id}[/dim]")
        elif cmd == "/tools":
            if self.agent is not None:
                conv.write("[dim]Tools:[/dim]")
                try:
                    for tool in sorted(
                        self.agent.tools,
                        key=lambda t: getattr(t, "__name__", ""),
                    ):
                        name = getattr(tool, "__name__", str(tool))
                        doc = (getattr(tool, "__doc__", "") or "").split("\n")[0]
                        conv.write(f"[dim]  {name}[/dim] — {doc[:100]}")
                except Exception:
                    conv.write("[dim]  (unavailable)[/dim]")
            conv.write("")
        elif cmd == "/stats":
            conv.write(f"[dim]{self._stats_text()}[/dim]")
        elif cmd in ("/quit", "/q"):
            self.exit()
        else:
            conv.write(f"[dim]Unknown: {cmd}. Try /help[/dim]")

    async def _start_turn(self, user_input: str) -> None:
        if self.agent is None or self._generating:
            return

        self._generating = True
        self._turn_count += 1
        self._pending_text = ""
        self._pending_reasoning = ""
        self._streaming_active = False

        conv = self.query_one("#conversation", RichLog)
        conv.write(f"\n[bold green]▸[/bold green] {user_input}\n")

        self._event_queue = asyncio.Queue()
        self._render_status()
        asyncio.create_task(self._drive_stream(user_input))
        self._poll_timer = self.set_interval(1 / 20, self._poll_events)

    async def _drive_stream(self, prompt: str) -> None:
        done_sent = False
        try:
            async for event in self.agent.stream(prompt, session=self.session):
                await self._event_queue.put(event)
        except asyncio.CancelledError:
            if not done_sent:
                await self._event_queue.put(("cancelled",))
                done_sent = True
        except Exception as exc:
            logger.error(f"agent stream crashed: {exc}")
            if not done_sent:
                await self._event_queue.put(("error", str(exc)))
                done_sent = True
        finally:
            if not done_sent:
                await self._event_queue.put(("done",))

    async def _poll_events(self) -> None:
        if not self._generating:
            return

        conv = self.query_one("#conversation", RichLog)
        had_events = False

        while not self._event_queue.empty():
            had_events = True
            try:
                event = self._event_queue.get_nowait()
            except asyncio.QueueEmpty:
                break

            if isinstance(event, tuple):
                signal = event[0]
                if signal == "done":
                    self._finish_turn()
                    return
                elif signal == "cancelled":
                    self._flush_pending()
                    conv.write("[dim]⏹ Cancelled[/dim]\n")
                    self._finish_turn()
                    return
                elif signal == "error":
                    self._flush_pending()
                    conv.write(f"[red]✗ {event[1]}[/red]\n")
                    self._finish_turn()
                    return
                continue

            if isinstance(event, TextDeltaChunk):
                if not self._streaming_active:
                    self._streaming_active = True
                    conv.write("[bold cyan]Assistant[/bold cyan]  ")
                self._pending_text += event.text
                continue

            if isinstance(event, ReasoningDeltaChunk):
                self._flush_pending()
                if not self._pending_reasoning:
                    conv.write("[dim italic]⟳ Thinking…[/dim italic]  ")
                self._pending_reasoning += event.text
                continue

            if isinstance(event, ToolCall):
                self._flush_pending()
                args_preview = _fmt_args(event.arguments)
                conv.write(
                    f"\n[bold yellow]⏺ {event.name}[/bold yellow]"
                    f"[dim] {args_preview}[/dim]"
                )
                continue

            if isinstance(event, ToolResult):
                resp = str(event.response)
                preview = resp[:500] + ("…" if len(resp) > 500 else "")
                color = "red" if event.is_error else "dim"
                conv.write(
                    f"\n[{color}]⎿ {preview}[/{color}]"
                )
                continue

            if isinstance(event, Usage):
                self._render_status()
                continue

            if isinstance(event, AssistantMessage):
                if not self._streaming_active and event.text:
                    self._streaming_active = True
                    conv.write("[bold cyan]Assistant[/bold cyan]  ")
                    self._pending_text = event.text
                continue

            if isinstance(event, Final):
                if event.is_error and event.text:
                    self._flush_pending()
                    conv.write(
                        f"\n[red]✗ {event.error_kind or 'error'}: "
                        f"{event.text[:200]}[/red]"
                    )
                continue

        if self._pending_text or self._pending_reasoning:
            self._flush_pending()
            self._render_status()

    def _flush_pending(self) -> None:

        conv = self.query_one("#conversation", RichLog)
        if self._pending_reasoning:
            conv.write(f"[dim italic]{self._pending_reasoning}[/dim italic]")
            self._pending_reasoning = ""
        if self._pending_text:
            conv.write(self._pending_text)
            self._pending_text = ""

        if self._streaming_active and not self._pending_text and not self._pending_reasoning:
            pass

    def _finish_turn(self) -> None:
        self._flush_pending()
        conv = self.query_one("#conversation", RichLog)
        conv.write("\n")
        self._streaming_active = False
        self._generating = False

        if self._poll_timer is not None:
            try:
                self._poll_timer.stop()
            except Exception:
                pass
            self._poll_timer = None

        self._render_status()
        self.query_one("#prompt", Input).focus()

    def _stats_text(self) -> str:
        if self.agent is None:
            return "no agent"
        a = self.agent
        total = a.total_prompt_tokens + a.total_completion_tokens
        return (
            f"turns: {self._turn_count} · "
            f"tokens: {total:,} in / {a.total_completion_tokens:,} out · "
            f"tools: {a.total_tool_calls:,}"
            f"{' (' + str(a.total_tool_failures) + ' errs)' if a.total_tool_failures else ''}"
        )

    def _render_status(self) -> None:
        status = self.query_one("#status-bar", Static)
        pulse = " ●" if self._generating else ""
        status.update(
            f" {self._model_id}{pulse} · {self._stats_text()}"
        )

    def action_cancel(self) -> None:
        if self._generating and self.agent is not None:
            self.agent._cancelled = True
            self.notify("Cancelling…", timeout=2)

    def action_clear_chat(self) -> None:
        conv = self.query_one("#conversation", RichLog)
        conv.clear()
        self.session = Session()
        if self.agent:
            self.agent.total_prompt_tokens = 0
            self.agent.total_completion_tokens = 0
            self.agent.total_cached_tokens = 0
            self.agent.total_tool_calls = 0
            self.agent.total_tool_failures = 0
        self._turn_count = 0
        self._render_status()
        self.notify("Session cleared", timeout=2)

    def action_focus_prompt(self) -> None:
        self.query_one("#prompt", Input).focus()

def _fmt_args(args: dict, max_items: int = 2) -> str:

    items = list(args.items())
    preview = items[:max_items]
    parts = [f"{k}={repr(v)[:60]}" for k, v in preview]
    if len(items) > max_items:
        parts.append("…")
    return ", ".join(parts)

def _short_model(model: str) -> str:

    return model.rsplit("/", 1)[-1] if "/" in model else model

def run() -> None:

    app = ChatTUI(Path.cwd())
    app.run()

def run_chat(
    project_dir: Path,
    model: str | None = None,
    agent_name: str = "chat",
) -> None:

    app = ChatTUI(project_dir, model=model, agent_name=agent_name)
    app.run()

if __name__ == "__main__":
    run()
