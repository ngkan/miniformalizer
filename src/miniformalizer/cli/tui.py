from __future__ import annotations

import hashlib
import time
from pathlib import Path
from typing import Optional

from textual.app import App, ComposeResult
from textual.binding import Binding
from textual.containers import Horizontal, Vertical
from textual.reactive import reactive
from textual.screen import ModalScreen
from textual.widgets import (
    Footer,
    Header,
    Input,
    Label,
    Log,
    RadioButton,
    RadioSet,
    RichLog,
    Static,
)

from ..autoformalization.harnesses.minigauss import prompts
from ..utils.project import load_project, preflight
from ..tasks import Registry, Task
from ..autoformalization.harnesses.minigauss import DEFAULT_AGENT, agent_names, spawn

class NewTaskModal(ModalScreen[Optional[dict]]):


    BINDINGS = [
        Binding("escape", "cancel", "Cancel"),
        Binding("ctrl+s", "submit", "Submit"),
    ]

    DEFAULT_CSS = """
    NewTaskModal {
        align: center middle;
    }
    #form {
        width: 72;
        height: auto;
        padding: 1 2;
        border: round $primary;
        background: $surface;
    }
    #form Label {
        margin-top: 1;
        color: $text;
    }
    #form Input {
        margin-bottom: 1;
    }
    #form RadioSet {
        margin-bottom: 1;
    }
    """

    def compose(self) -> ComposeResult:
        with Vertical(id="form"):
            yield Label("[b]New task[/b]")
            yield Label("Workflow:")
            with RadioSet(id="wf"):
                yield RadioButton("prove", value=True)
                yield RadioButton("autoprove")
                yield RadioButton("formalize")
                yield RadioButton("autoformalize")
            yield Label("Agent:")
            with RadioSet(id="agent"):
                for i, name in enumerate(agent_names()):
                    yield RadioButton(name, value=(i == 0))
            yield Label("Target (theorem name or informal claim):")
            yield Input(id="target", placeholder="e.g. Main.lemma_17")
            yield Label("Source file (autoformalize only):")
            yield Input(id="source", placeholder="e.g. paper.pdf")
            yield Label("Output file (autoformalize only):")
            yield Input(id="out", value="Out.lean")
            yield Static("[dim]ctrl+s submit   esc cancel[/dim]")

    def action_cancel(self) -> None:
        self.dismiss(None)

    def action_submit(self) -> None:
        self._submit()

    def on_input_submitted(self, _event: Input.Submitted) -> None:
        self._submit()

    def _submit(self) -> None:
        wf_set = self.query_one("#wf", RadioSet)
        btn = wf_set.pressed_button
        if btn is None:
            return
        workflow = str(btn.label).strip()
        target = self.query_one("#target", Input).value.strip()
        if not target:
            self.notify("target required", severity="error")
            return
        source = self.query_one("#source", Input).value.strip() or None
        out = self.query_one("#out", Input).value.strip() or "Out.lean"
        if workflow == "autoformalize" and not source:
            self.notify("autoformalize requires source", severity="error")
            return

        agent_set = self.query_one("#agent", RadioSet)
        agent_btn = agent_set.pressed_button
        agent_name = str(agent_btn.label).strip() if agent_btn else None

        self.dismiss({
            "workflow": workflow,
            "target": target,
            "source": source,
            "out": out,
            "agent": agent_name,
        })

class DetailModal(ModalScreen[None]):
    BINDINGS = [
        Binding("escape", "dismiss", "Close"),
        Binding("q", "dismiss", "Close"),
    ]

    DEFAULT_CSS = """
    DetailModal {
        align: center middle;
    }
    #detail {
        width: 92;
        height: 80%;
        padding: 1 2;
        border: round $primary;
        background: $surface;
        overflow-y: auto;
    }
    """

    def __init__(self, task: Task) -> None:
        super().__init__()
        self.task = task

    def compose(self) -> ComposeResult:
        t = self.task
        lines = [
            f"[b]Task {t.id}[/b]",
            f"workflow:    {t.workflow}",
            f"target:      {t.target}",
            f"status:      {t.status}",
            f"lean_status: {t.status_detail or '-'}",
            f"agent:       {t.agent or '-'}",
            f"progress:    {t.progress or '-'}",
            f"error:       {t.error or '-'}",
            "",
            "[b]Events[/b]",
        ]
        with Vertical(id="detail"):
            yield Static("\n".join(lines))
            yield Log(id="log", highlight=True)

    def on_mount(self) -> None:
        log = self.query_one(Log)
        for ev in self.task.events[-50:]:
            log.write_line(ev)

_AGENT_PALETTE = ["cyan", "magenta", "yellow", "blue", "green", "red",
                  "bright_cyan", "bright_magenta", "bright_yellow"]

_STATUS_ICON = {
    "queued":    ("[dim]○[/dim]",    "dim"),
    "running":   ("[cyan]●[/cyan]",  "cyan"),
    "complete":  ("[green]✔[/green]","green"),
    "failed":    ("[red]✗[/red]",    "red"),
    "cancelled": ("[yellow]⊘[/yellow]", "yellow"),
}

def _agent_color(name: str) -> str:
    idx = int(hashlib.md5(name.encode()).hexdigest(), 16) % len(_AGENT_PALETTE)
    return _AGENT_PALETTE[idx]

class OrchestratorTUI(App):


    TITLE = "MiniFormalizer"
    SUB_TITLE = "lean4 autoformalization"

    CSS = """
    Screen {
        layout: vertical;
    }
    #body {
        height: 1fr;
    }
    #chat {
        width: 2fr;
        border: round $primary;
    }
    #sidebar {
        width: 1fr;
        layout: vertical;
        border: round $secondary;
    }
    #counts {
        height: auto;
        min-height: 10;
        padding: 1 2;
        border-bottom: solid $secondary;
    }
    #task-list {
        height: 1fr;
        padding: 0 0;
    }
    #cmd {
        height: 3;
        border: round $accent;
        padding: 0 1;
    }
    """

    BINDINGS = [
        Binding("ctrl+n", "new_task", "New"),
        Binding("ctrl+x", "cancel_task", "Cancel"),
        Binding("ctrl+d", "show_detail", "Detail"),
        Binding("ctrl+r", "refresh", "Refresh"),
        Binding("ctrl+q", "quit", "Quit"),
    ]

    selected_id: reactive[Optional[str]] = reactive(None)

    def __init__(self, project_dir: Path) -> None:
        super().__init__()
        self.project = load_project(project_dir)
        self.registry = Registry(self.project.state_path)
        self.registry.load_if_exists()
        self._last_mtime = 0.0
        self._log_cursor: dict[str, int] = {}
        self._known_tasks: set[str] = set()
        self._announced_done: set[str] = set()

    def compose(self) -> ComposeResult:
        yield Header()
        with Horizontal(id="body"):
            yield RichLog(id="chat", highlight=True, markup=True, auto_scroll=True)
            with Vertical(id="sidebar"):
                yield Static(id="counts")
                yield RichLog(id="task-list", highlight=True, markup=True)
        yield Input(
            id="cmd",
            placeholder="prove <theorem>  |  autoprove <theorem>  |  ctrl+n for form",
        )
        yield Footer()

    def on_mount(self) -> None:
        try:
            preflight(self.project)
        except RuntimeError as exc:
            self.notify(f"preflight: {exc}", severity="warning", timeout=8)

        chat = self.query_one("#chat", RichLog)
        chat.write(f"[bold]MiniFormalizer[/bold]  [dim]{self.project.name}[/dim]")
        chat.write(f"[dim]root: {self.project.lean_root}[/dim]")
        chat.write("[dim]Commands: prove · autoprove · formalize · cancel <id> · detail <id>[/dim]")
        chat.write("[dim]Keyboard: ctrl+n new  ctrl+d detail  ctrl+x cancel  ctrl+q quit[/dim]")
        chat.write("")

        self._render_counts()
        self._load_existing_events()
        self.set_interval(1.0, self._tick)

    def _tick(self) -> None:
        try:
            mtime = self.project.state_path.stat().st_mtime
        except FileNotFoundError:
            mtime = 0.0
        if mtime > self._last_mtime:
            self.registry.load_if_exists()
            self._last_mtime = mtime

        self._render_counts()
        self._render_task_list()
        self._stream_new_events()

    def _load_existing_events(self) -> None:

        chat = self.query_one("#chat", RichLog)
        tasks = list(self.registry.list())
        if not tasks:
            return
        chat.write("[dim]─── existing tasks ───[/dim]")
        for t in tasks:
            self._known_tasks.add(t.id)
            icon, color = _STATUS_ICON.get(t.status, ("?", "white"))
            agent = t.agent or "-"
            ac = _agent_color(agent)
            chat.write(
                f"{icon} [b]{t.id}[/b]  [dim]{t.workflow}[/dim] {t.target}"
                f"  [{ac}]{agent}[/{ac}]"
            )
            for ev in t.events[-5:]:
                chat.write(f"    [dim]{ev}[/dim]")
            self._log_cursor[t.id] = len(t.events)
            if t.status in ("complete", "failed", "cancelled"):
                self._announced_done.add(t.id)
        chat.write("")
        self._render_task_list()

    def _render_counts(self) -> None:
        counts = self.registry.counts()
        total = sum(counts.values()) or 1
        done_pct = int(100 * counts.get("complete", 0) / total)
        lines = [
            f"[b]{self.project.name}[/b]",
            "",
            f"[dim]○[/dim] queued    [b]{counts.get('queued', 0):>3}[/b]",
            f"[cyan]●[/cyan] running   [b]{counts.get('running', 0):>3}[/b]",
            f"[green]✔[/green] complete  [b]{counts.get('complete', 0):>3}[/b]",
            f"[red]✗[/red] failed    [b]{counts.get('failed', 0):>3}[/b]",
            f"[yellow]⊘[/yellow] cancelled [b]{counts.get('cancelled', 0):>3}[/b]",
            "",
            f"[dim]{done_pct}% of {total}[/dim]",
        ]
        self.query_one("#counts", Static).update("\n".join(lines))

    def _render_task_list(self) -> None:
        tlog = self.query_one("#task-list", RichLog)
        tlog.clear()
        for t in self.registry.list():
            icon, _ = _STATUS_ICON.get(t.status, ("?", "white"))
            label = _clip(t.target, 16)
            tlog.write(f"{icon} [dim]{t.id}[/dim] {label}")

    def _stream_new_events(self) -> None:
        chat = self.query_one("#chat", RichLog)
        for t in self.registry.list():
            is_new = t.id not in self._known_tasks
            if is_new:
                self._known_tasks.add(t.id)
                agent = t.agent or "-"
                ac = _agent_color(agent)
                chat.write("")
                chat.write(
                    f"[{ac}]▶ {t.id}[/{ac}]  [b]{t.workflow}[/b] [dim]{t.target}[/dim]"
                    f"  [{ac}]{agent}[/{ac}]"
                )
                self.selected_id = t.id

            shown = self._log_cursor.get(t.id, 0)
            if len(t.events) > shown:
                agent = t.agent or t.id
                ac = _agent_color(agent)
                for ev in t.events[shown:]:
                    chat.write(f"  [{ac}]{agent}[/{ac}] [dim]│[/dim] {ev}")
                self._log_cursor[t.id] = len(t.events)

            if t.status in ("complete", "failed", "cancelled") and t.id not in self._announced_done:
                self._announced_done.add(t.id)
                color = {"complete": "green", "failed": "red", "cancelled": "yellow"}[t.status]
                icon = {"complete": "✔", "failed": "✗", "cancelled": "⊘"}[t.status]
                extra = f"  [dim]{t.error}[/dim]" if t.status == "failed" and t.error else ""
                chat.write(
                    f"  [{color}]{icon} {t.id}[/{color}]"
                    f" [dim]{t.status} · {_elapsed(t)}[/dim]{extra}"
                )
                chat.write("")

    def on_input_submitted(self, event: Input.Submitted) -> None:
        text = event.value.strip()
        event.input.clear()
        if not text:
            return
        self._handle_command(text)

    def _handle_command(self, text: str) -> None:
        parts = text.split(maxsplit=1)
        cmd = parts[0].lower().lstrip("/")
        arg = parts[1].strip() if len(parts) > 1 else ""

        if cmd in ("prove", "autoprove", "formalize"):
            if not arg:
                self.notify(f"{cmd} requires a target", severity="error")
                return
            self._launch(workflow=cmd, target=arg, source=None, out="Out.lean", agent=None)
        elif cmd == "autoformalize":
            self.notify("use ctrl+n — autoformalize requires a source file", severity="warning")
        elif cmd in ("n", "new"):
            self.action_new_task()
        elif cmd in ("q", "quit"):
            self.action_quit()
        elif cmd in ("c", "cancel"):
            if arg:
                if self.registry.cancel(arg):
                    self.notify(f"cancelled {arg}")
                else:
                    self.notify(f"nothing to cancel: {arg}", severity="warning")
            else:
                self.action_cancel_task()
        elif cmd in ("d", "detail"):
            if arg:
                t = self.registry.get(arg)
                if t:
                    self.push_screen(DetailModal(t))
                else:
                    self.notify(f"task not found: {arg}", severity="error")
            else:
                self.action_show_detail()
        else:
            self.notify(f"unknown command: {cmd}", severity="warning")

    def action_refresh(self) -> None:
        self._tick()

    def action_show_detail(self) -> None:
        tid = self.selected_id
        if tid is None:
            tasks = list(self.registry.list())
            if not tasks:
                self.notify("no tasks")
                return
            tid = tasks[-1].id
        t = self.registry.get(tid)
        if t is None:
            return
        self.push_screen(DetailModal(t))

    def action_cancel_task(self) -> None:
        if self.selected_id is None:
            self.notify("no task selected — use: cancel <task-id>")
            return
        if self.registry.cancel(self.selected_id):
            self.notify(f"cancelled {self.selected_id}")
        else:
            self.notify("nothing to cancel", severity="warning")

    def action_new_task(self) -> None:
        def _on_close(result: Optional[dict]) -> None:
            if result:
                self._launch(**result)

        self.push_screen(NewTaskModal(), _on_close)

    def _launch(self, workflow, target, source, out, agent):
        if workflow == "autoformalize":
            assert source
            prompt = prompts.autoformalize(source, target, out)
        else:
            prompt = getattr(prompts, workflow)(target)
        agent_name = agent or self.project.agent or DEFAULT_AGENT
        task = self.registry.new(workflow, target)
        self.registry.update(task.id, agent=agent_name)
        extra = self.project.agent_config(agent_name)
        spawn(task, self.registry, prompt, agent_name=agent_name, extra=extra)
        self.notify(f"launched {task.id} via {agent_name}")

def _elapsed(t: Task) -> str:
    if t.start_time is None:
        return "-"
    end = t.end_time if t.end_time is not None else time.time()
    s = int(end - t.start_time)
    if s < 60:
        return f"{s}s"
    if s < 3600:
        return f"{s // 60}m{s % 60:02d}s"
    return f"{s // 3600}h{(s % 3600) // 60:02d}m"

def _clip(s: Optional[str], n: int) -> str:
    s = s or ""
    return s if len(s) <= n else s[: n - 1] + "…"

def run() -> None:
    app = OrchestratorTUI(Path.cwd())
    app.run()

if __name__ == "__main__":
    run()
