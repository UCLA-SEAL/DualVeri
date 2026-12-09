#!/usr/bin/env python3
"""Step-mode terminal UI for lean-mcp-agent.

All step-mode rendering — turn report, screen clear, single-key
continue/quit prompt, JSON decoding, color/icons — lives here so
`lean_mcp_agent.py` can stay focused on orchestration, MCP, dispatch,
and cost tracking.

Built on `rich` for Panel / Syntax / colors and `termios` for the
single-key prompt.
"""

from __future__ import annotations

import asyncio
import json
import sys
import termios
import tty
from contextlib import nullcontext
from typing import Any

from rich.console import Console
from rich.panel import Panel
from rich.syntax import Syntax
from rich.text import Text

OUTPUT_DISPLAY_CAP = 3000

_console = Console()


def clear_screen() -> None:
    """Move the cursor home and clear the visible viewport (scrollback
    is preserved so previous turns remain reachable by scrolling)."""
    _console.clear()


def status(message: str, *, active: bool = True):
    """Spinner + message context manager for long awaits (LLM call,
    MCP tool call, lake env lean) so the user gets visible progress
    instead of a frozen terminal. If `active` is False, returns a no-op
    so callers can use one `with` block regardless of mode."""
    if not active:
        return nullcontext()
    return _console.status(f"[cyan]●[/] {message}", spinner="dots")


def _try_render_json_text(output_text: str) -> Text | None:
    """If `output_text` is JSON of a known lean-lsp-mcp shape, return a
    styled `Text` with `\\n` escapes decoded and severity colored; else
    None. Recognised shapes: `{diagnostics: [...]}` (run_code/verify),
    `{declarations: [...]}` (file_outline)."""
    stripped = output_text.strip()
    if not stripped.startswith("{"):
        return None
    try:
        data = json.loads(stripped)
    except (json.JSONDecodeError, ValueError):
        return None
    if not isinstance(data, dict):
        return None
    text = Text()
    if "diagnostics" in data:
        text.append(
            f"success={data.get('success')}  " f"timed_out={data.get('timed_out')}\n",
            style="dim",
        )
        diagnostics = data.get("diagnostics") or []
        text.append(f"diagnostics: {len(diagnostics)}\n", style="dim")
        severity_style = {
            "error": "red",
            "warning": "yellow",
            "info": "cyan",
        }
        for diagnostic in diagnostics:
            severity = diagnostic.get("severity", "?")
            line = diagnostic.get("line", "?")
            column = diagnostic.get("column", "?")
            style = severity_style.get(severity, "")
            text.append(
                f"  [{severity} @ {line}:{column}]\n",
                style=f"bold {style}".strip(),
            )
            for message_line in str(diagnostic.get("message", "")).splitlines():
                text.append(f"    {message_line}\n", style=style)
        return text
    if "declarations" in data:
        imports = data.get("imports") or []
        if imports:
            text.append(
                "imports: " + ", ".join(map(str, imports)) + "\n",
                style="dim",
            )
        declarations = data.get("declarations") or []
        text.append(f"declarations: {len(declarations)}\n", style="dim")
        for declaration in declarations:
            name = declaration.get("name", "?")
            kind = declaration.get("kind", "?")
            start_line = declaration.get("start_line", "?")
            end_line = declaration.get("end_line", "?")
            text.append(f"  {name}", style="bold")
            text.append(
                f"  ({kind})  L{start_line}-{end_line}\n",
                style="dim",
            )
            signature = declaration.get("type_signature")
            if signature:
                for signature_line in str(signature).splitlines():
                    text.append(f"      {signature_line}\n", style="cyan")
        return text
    return None


def _render_tool_output(output_text: str, display_cap: int) -> Text:
    """Render one tool output for the terminal: decode known JSON shapes
    (severity-coloured), fall back to raw text, then cap to
    `display_cap` chars (full untruncated text stays in transcript.json)."""
    text = _try_render_json_text(output_text)
    if text is None:
        text = Text(output_text)
    plain = text.plain
    if len(plain) > display_cap:
        trimmed = len(plain) - display_cap
        capped = Text(plain[:display_cap])
        capped.append(
            f"\n… [+{trimmed} chars trimmed for display — "
            "full output in transcript.json]",
            style="dim italic",
        )
        return capped
    return text


def _tool_status(tool_name: str, tool_output: str) -> tuple[str, str]:
    """Return `(icon, rich_style)` for a tool call's header line."""
    if tool_name == "submit_proof":
        if "PROOF ACCEPTED" in tool_output:
            return "⤴ ACCEPTED", "bold green"
        return "⤴ REJECTED", "bold red"
    if tool_output.startswith("BLOCKED by access guard"):
        return "⊘ blocked", "bold yellow"
    if tool_output.startswith("ERROR"):
        return "✗ error", "red"
    if '"success": false' in tool_output or '"success":false' in tool_output:
        return "✗ failed", "red"
    return "✓", "green"


def _lean_code_widget(code: str) -> Syntax:
    """Render a multi-line Lean snippet with syntax highlighting (uses
    Pygments' `lean4` lexer when available; falls back to plain text)."""
    return Syntax(
        code,
        "lean4",
        theme="ansi_dark",
        line_numbers=False,
        background_color="default",
        word_wrap=False,
    )


def _getch() -> str:
    fd = sys.stdin.fileno()
    old_attrs = termios.tcgetattr(fd)
    try:
        tty.setraw(fd)
        ch = sys.stdin.read(1)
    finally:
        termios.tcsetattr(fd, termios.TCSADRAIN, old_attrs)
    return ch


async def _confirm(prompt_markup: str) -> bool:
    """Single-key gate: Enter (proceed) or q / Ctrl-C / Ctrl-D (quit);
    any other key is ignored and the prompt is re-shown so a stray
    Backspace or arrow key never advances the run."""
    _console.print()
    while True:
        _console.print(prompt_markup, end="")
        answer = await asyncio.to_thread(_getch)
        if answer in ("\r", "\n"):
            _console.print()
            return True
        if answer in ("q", "Q", "\x03", "\x04"):
            _console.print()
            return False
        _console.print("  [dim](ignored — press Enter or q)[/]")


async def confirm_continue() -> bool:
    """Prompt the user to proceed to the next turn."""
    return await _confirm("[dim]continue?  [Enter = next turn  |  q = quit] ›[/] ")


async def confirm_start() -> bool:
    """Prompt the user to start the first LLM call, after the initial
    prompt has been shown (--step mode)."""
    return await _confirm(
        "[bold cyan]Press Enter to start the agent[/]  [dim](q = quit) ›[/] "
    )


def print_initial_prompt(system_prompt: str, task_prompt: str) -> None:
    """Render the exact turn-0 input the model will receive — the system
    instructions and the user/task prompt — in a fresh frame, before any
    LLM call. Used by the --step gate so the user can read the prompt and
    press Enter to start (or q to quit)."""
    clear_screen()
    _console.print(
        Panel(
            Text(system_prompt),
            title="[bold]INITIAL PROMPT · system instructions[/]",
            title_align="left",
            border_style="dim",
            expand=True,
        )
    )
    _console.print()
    _console.print(
        Panel(
            Text(task_prompt),
            title="[bold]INITIAL PROMPT · user / task (turn 0 input)[/]",
            title_align="left",
            border_style="cyan",
            expand=True,
        )
    )


def print_turn_report(
    turn_record: dict,
    call_log: list[dict],
    totals: dict,
    running_cost: float | None,
) -> None:
    """Render one turn's full report. Clears the screen first so each
    turn appears in a fresh frame."""
    clear_screen()
    _print_turn_header(turn_record, totals, running_cost)
    _print_reasoning(turn_record)
    _print_assistant(turn_record)
    _print_call_log(call_log)


def _print_reasoning(turn_record: dict) -> None:
    """Render the model's reasoning-summary section. Shown only when
    --show-reasoning was passed — signalled by the `reasoning_summary`
    key existing in `turn_record`. When the model returned an empty
    summary this turn, a placeholder line makes that explicit so the
    user knows the flag is still active and just produced nothing."""
    if "reasoning_summary" not in turn_record:
        return
    text = turn_record["reasoning_summary"]
    _console.print()
    _console.print("[bold yellow]model reasoning:[/]")
    if not text:
        _console.print("  [dim italic](no reasoning summary this turn)[/]")
        return
    _console.print(
        Panel(
            _render_tool_output(text, OUTPUT_DISPLAY_CAP),
            border_style="yellow",
            expand=True,
        )
    )


def _print_turn_header(
    turn_record: dict,
    totals: dict,
    running_cost: float | None,
) -> None:
    usage = turn_record["usage"]
    cost_label = f"${running_cost:.4f}" if running_cost is not None else "n/a"
    header = Text()
    header.append("this turn   ", style="dim")
    header.append(f"{turn_record['llm_seconds']}s   ", style="white")
    header.append(
        f"tokens in={usage['input_tokens']} "
        f"(cached {usage.get('cached_input_tokens', 0)}) "
        f"out={usage['output_tokens']} "
        f"reasoning={usage['reasoning_tokens']}\n",
        style="white",
    )
    header.append("cumulative  ", style="dim")
    header.append(f"{round(totals['llm_seconds'], 1)}s   ", style="white")
    header.append(
        f"tokens in={totals['input_tokens']} "
        f"(cached {totals['cached_input_tokens']}) "
        f"out={totals['output_tokens']} "
        f"reasoning={totals['reasoning_tokens']}   ",
        style="white",
    )
    header.append(f"cost ≈ {cost_label}", style="bold green")
    _console.print(
        Panel(
            header,
            title=f"[bold]TURN {turn_record['turn']}[/]",
            title_align="left",
            border_style="cyan",
            expand=True,
        )
    )


def _print_assistant(turn_record: dict) -> None:
    text = turn_record.get("assistant_text") or ""
    if not text:
        return
    _console.print()
    _console.print("[bold]assistant said:[/]")
    _console.print(Panel(text, border_style="dim", expand=True))


def _print_call_log(call_log: list[dict]) -> None:
    if not call_log:
        _console.print()
        _console.print("[dim](no tool calls this turn)[/]")
        return
    for index, entry in enumerate(call_log, start=1):
        tool_name = entry["name"]
        tool_output = str(entry["output"])
        icon, icon_style = _tool_status(tool_name, tool_output)
        _console.print()
        _console.print(
            f"[{icon_style}]{icon}[/]  "
            f"[bold]tool call {index}/{len(call_log)}: {tool_name}[/]"
        )
        _print_call_args(entry.get("args") or {})
        _console.print("  [dim]output:[/]")
        _console.print(
            Panel(
                _render_tool_output(tool_output, OUTPUT_DISPLAY_CAP),
                border_style="dim",
                expand=True,
            )
        )


def _print_call_args(arguments: dict) -> None:
    if not isinstance(arguments, dict) or not arguments:
        _console.print("  [dim](no arguments)[/]")
        return
    for arg_name, arg_value in arguments.items():
        if isinstance(arg_value, str) and "\n" in arg_value:
            _console.print(f"  [dim]{arg_name}:[/]")
            _console.print(
                Panel(
                    _lean_code_widget(arg_value),
                    border_style="dim",
                    expand=True,
                )
            )
        else:
            _console.print(f"  [dim]{arg_name}:[/] {arg_value}")
