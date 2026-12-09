#!/usr/bin/env python3
"""Minimal agentic Lean prover wired to the `lean-lsp-mcp` MCP server.

What this experiment shows
--------------------------
An LLM agent can prove a LeanDBProof theorem WITHOUT the whole library
being pasted into the prompt. The `proof_pipeline/step2/.../baseline` arm does
the opposite: `baseline/agent/lean_refs.py` slims `Basic.lean` + every
`Lemma/*` file and dumps all of it into every single LLM call. That
prompt is large and grows with the library.

Here the agent instead gets *tools* and decides what to look at:
  - `project_tree` : enumerate the project's Lean modules.
  - the `lean_*` tools from `lean-lsp-mcp` : search Mathlib + LeanDBProof,
    outline files, inspect goal states, hover types, elaborate snippets.
  - `submit_proof` : authoritative `lake env lean` check + artifact dump.
The prompt stays small and constant.

Access control
--------------
`LeanDBProof/LeanDBProof/Corollary/` holds the worked answer for this
task. Every tool call is screened by `guard_check`; anything naming
`Corollary` is rejected before it reaches a tool, and logged.

Cost tracking
-------------
Every LLM turn records token usage (including cached input) + wall-clock
seconds. Per-turn and total figures, plus an estimated USD cost from
`MODEL_PRICING`, land in `result/<run>/{summary,transcript}.json`.

Usage
-----
    pip install mcp rich            # one-time; `openai` already present
    python -m proof_pipeline.proof_agent.lean_mcp_agent --dry-run  # wiring, no LLM
    python -m proof_pipeline.proof_agent.lean_mcp_agent            # live (paid) run
    python -m proof_pipeline.proof_agent.lean_mcp_agent --step     # pause each turn
"""

from __future__ import annotations

import argparse
import asyncio
import json
import os
import re
import subprocess
import sys
import time
import uuid
from contextlib import asynccontextmanager
from dataclasses import dataclass
from datetime import datetime, timedelta
from pathlib import Path
from typing import Any

AGENT_DIR = Path(__file__).resolve().parent
REPO_ROOT = AGENT_DIR.parents[2]
LEANDB_ROOT = REPO_ROOT / "LeanDBProof"
LEANDB_SOURCE = LEANDB_ROOT / "LeanDBProof"
OPENAI_KEY_FILE = REPO_ROOT / "proof_pipeline" / "_shared" / "openai.key"
RESULT_ROOT = AGENT_DIR / "result"
SCRATCH_LEAN_PREFIX = "_mcp_agent_scratch_"


def _scratch_lean_file() -> Path:
    """A fresh, unique scratch-file path inside `LEANDB_ROOT`."""
    return LEANDB_ROOT / f"{SCRATCH_LEAN_PREFIX}{uuid.uuid4().hex}.lean"


REASONING_MODELS = {
    "gpt-5",
    "gpt-5.1",
    "gpt-5.2",
    "gpt-5.5",
    "gpt-5.5-pro",
    "gpt-5-codex",
    "gpt-5.1-codex",
    "gpt-5.1-codex-max",
    "gpt-5.1-codex-mini",
    "gpt-5.2-codex",
    "gpt-5.3-codex",
}

MODEL_PRICING = {
    "gpt-5.5": {"input": 5.00, "cached_input": 0.50, "output": 30.00},
    "gpt-5.5-pro": {"input": 30.00, "cached_input": 3.00, "output": 180.00},
    "gpt-5-codex": {"input": 1.25, "cached_input": 0.125, "output": 10.00},
}

SUBMIT_REMINDER_TURNS = 5


@dataclass
class RunConfig:
    """Knobs for one invocation of `run_agent`. Mirrors the CLI flags so
    the same config can come from argparse or be built directly in a
    per-triplet runner under `proof_pipeline/proof_agent/*`."""

    model: str = "gpt-5.5"
    reasoning_effort: str = "medium"
    max_turns: int = 24
    max_tokens: int = 65536
    tool_output_cap: int = 16000
    step: bool = False
    show_reasoning: bool = False
    forbidden_substrings: tuple[str, ...] = ("corollary",)
    task_label: str = "lean_proof"
    log_tag: str = ""


SYSTEM_PROMPT = """\
You are an autonomous Lean 4 theorem-proving agent working inside the
LeanDBProof project: a Lean 4 formalization of PySpark / Spark DataFrame
semantics.

The project source is NOT in this prompt. Discover what you need with
your tools:
  - project_tree : list the project's Lean modules and their paths.
  - lean_* tools : the lean-lsp-mcp toolset — outline a file, inspect
                   goal states and hover types, search Mathlib +
                   LeanDBProof, and elaborate Lean code. Each tool
                   carries its own description; rely on those.
  - submit_proof : submit final Lean source for an authoritative
                   `lake env lean` check.

Suggested workflow:
  1. Browse project_tree to see what modules exist.
  2. Use `lean_file_outline` on the relevant PropertySkeleton/* and
     Lemma/* modules to read declaration signatures; use the search
     tools and
     `lean_hover_info` to pin down exact names and types.
  3. Draft the theorem + proof, reusing existing LeanDBProof lemmas.
  4. Elaborate it with `lean_run_code`; fix every error.
  5. As soon as your code elaborates with no errors and no sorry, call
     submit_proof with that exact source. `lean_run_code` succeeding is
     NOT the goal — only submit_proof finishes the run. If submit_proof
     reports problems, fix and resubmit.

Hard rules (violations are blocked and logged):
  - NEVER read, search, or import anything named `Corollary`. That
    directory holds the worked answers; using it is cheating.
  - NEVER use `sorry`, `admit`, `axiom`, `opaque`, `constant`, or
    `native_decide`. The proof must be complete and honest.
  - Reuse the project's own definitions and lemmas; do not re-axiomatize.
  - Keep Lean lines <= 88 columns.
  - Be economical: outline/search first, fetch detail only as needed.
"""

TASK_PROMPT = """\
Task: prove a *sum aggregation-decomposition* theorem in LeanDBProof.

Informal statement:
  Summing a numeric column over an entire `Database` equals the result
  of (1) grouping the database by some key with `Database.groupBy`,
  (2) summing that column within each resulting sub-database, and
  (3) summing those per-group subtotals.

  i.e. a global column-sum = the sum over groups of each group's
  column-sum.

The project already formalizes a family of aggregation-decomposition
meta-properties and group-by lemmas. Find them yourself, pick the `sum`
aggregator, and produce a complete, elaborating Lean proof of the
statement above. Put the theorem in a single Lean file that `import`s
the LeanDBProof modules you need, then call submit_proof.
"""


def guard_check(
    tool_name: str,
    arguments: dict[str, Any],
    forbidden_substrings: tuple[str, ...],
) -> tuple[str, str] | None:
    """Screen a pending tool call against the run's forbidden list.

    Returns `(opaque_rejection_message, matched_substring)` if any
    forbidden substring (case-insensitive) appears in the JSON-
    serialised arguments, else None. The agent only ever sees the
    opaque message — it must not learn from the rejection text which
    forbidden paths exist; `matched_substring` is recorded in the
    guard log for our own audit."""
    serialized_arguments = json.dumps(arguments, ensure_ascii=False).lower()
    for substring in forbidden_substrings:
        if substring in serialized_arguments:
            message = (
                "BLOCKED by access guard: this call is not allowed for "
                "this run. Try a different approach."
            )
            return message, substring
    return None


_LEAN_DECL_RE = re.compile(
    r"^[ \t]*(?:noncomputable\s+|private\s+|protected\s+|partial\s+)*"
    r"(?:(?P<kw>def|theorem|lemma|abbrev|inductive|structure|class|instance))"
    r"\s+(@\[[^\]]*\]\s+)?"
    r"(?P<name>[A-Za-z_][\w'.]*)",
    re.MULTILINE,
)
_LEAN_CTOR_RE = re.compile(r"^[ \t]*\|\s+(?P<name>[A-Za-z_][\w']*)")
_LEAN_BLOCK_COMMENT = re.compile(r"/-.*?-/", re.DOTALL)
_LEAN_LINE_COMMENT = re.compile(r"--[^\n]*")
_PROJECT_NAMESPACE_PREFIX = "LeanDBProof."
_COLLAPSE_PREFIX_THRESHOLD = 3
_MAX_CTORS_SHOWN = 8
_MAX_TOPLEVEL_SHOWN = 40


def _file_decl_records(lean_path: Path) -> list[dict]:
    """Best-effort regex parse of `lean_path` returning per-declaration
    records `[{name, kw, ctors}, ...]`. `name` is namespace-qualified
    (top of the file plus any `namespace ...` block). `kw` is the
    Lean keyword (`def` / `theorem` / `inductive` / ...). For inductive
    types, `ctors` is the list of constructor names parsed from the
    block body until the next blank-line-then-keyword or top-level
    declaration. Comments are stripped first; decorator keywords
    (`noncomputable` etc.) and `@[attr]` annotations are tolerated."""
    try:
        source = lean_path.read_text(encoding="utf-8")
    except OSError:
        return []
    stripped = _LEAN_LINE_COMMENT.sub("", _LEAN_BLOCK_COMMENT.sub("", source))
    namespace_stack: list[str] = []
    records: list[dict] = []
    seen: set[str] = set()
    lines = stripped.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        bare = line.lstrip()
        if bare.startswith("namespace "):
            namespace_stack.append(bare.split()[1].rstrip())
            i += 1
            continue
        if bare.startswith("end ") and namespace_stack:
            tail = bare.split(maxsplit=1)[1].strip() if " " in bare else ""
            if tail == namespace_stack[-1] or tail == "":
                namespace_stack.pop()
            i += 1
            continue
        match = _LEAN_DECL_RE.match(line)
        if not match:
            i += 1
            continue
        keyword = match.group("kw")
        name = match.group("name")
        qualified = ".".join(namespace_stack + [name]) if namespace_stack else name
        ctors: list[str] = []
        if keyword == "inductive":
            j = i + 1
            while j < len(lines):
                ctor_match = _LEAN_CTOR_RE.match(lines[j])
                if ctor_match:
                    ctors.append(ctor_match.group("name"))
                    j += 1
                    continue
                next_bare = lines[j].lstrip()
                if next_bare.startswith(
                    ("namespace ", "end ", "deriving")
                ) or _LEAN_DECL_RE.match(lines[j]):
                    break
                j += 1
        if qualified not in seen:
            seen.add(qualified)
            records.append({"name": qualified, "kw": keyword, "ctors": ctors})
        i += 1
    return records


def _strip_project_prefix(name: str) -> str:
    """Drop the leading `LeanDBProof.` namespace if present (it's on
    everything; carrying it everywhere is noise)."""
    if name.startswith(_PROJECT_NAMESPACE_PREFIX):
        return name[len(_PROJECT_NAMESPACE_PREFIX) :]
    return name


def _project_tree_wrap_width() -> int:
    """Pick a wrap width for `tool_project_tree`'s per-file declaration
    summaries based on the current display. Honours `$COLUMNS` if set,
    otherwise asks the OS for the TTY width (or a reasonable fallback
    when stdout is a pipe / file). Subtracts a margin for the panel
    border + indent + a couple of safety cells, then clamps to a
    [40, 120] range so the result stays readable on any width and so
    LLM token cost from extra wrapping does not blow up on huge
    terminals."""
    import shutil

    columns_env = os.environ.get("COLUMNS")
    if columns_env and columns_env.isdigit():
        columns = int(columns_env)
    else:
        columns = shutil.get_terminal_size((100, 24)).columns
    return max(40, min(columns - 12, 120))


def _wrap_entries(entries: list[str], width: int, indent: str) -> str:
    """Comma-separated `entries` wrapped at `width`, with each entry
    kept whole on a single line. `indent` is applied to every emitted
    line. Used by `_file_decl_summary` so the natural wrap break is
    between entries, never inside one (e.g. `ColumnRef (head, tail)`
    stays intact instead of splitting around its inner comma)."""
    lines: list[str] = []
    current = indent
    for index, entry in enumerate(entries):
        piece = entry + ("," if index < len(entries) - 1 else "")
        addition = (" " + piece) if current != indent else piece
        if len(current) + len(addition) > width and current != indent:
            lines.append(current)
            current = indent + piece
        else:
            current += addition
    if current.strip():
        lines.append(current)
    return "\n".join(lines)


def _file_decl_summary(lean_path: Path) -> list[str]:
    """Declaration summary entries for `lean_path`. Each entry is one
    item the agent should be able to recognise on its own:
      - `LeanDBProof.` prefix stripped;
      - sets of siblings under a common dotted prefix
        (e.g. `Database.groupBy_sum_length`, `Database.groupBy_perm`, …)
        collapsed to one `Prefix.*` entry when ≥ `_COLLAPSE_PREFIX_THRESHOLD`
        of them appear (with a 3-name sample);
      - inductive types rendered as `Type (ctor, ctor, …)`;
      - the overall list capped at `_MAX_TOPLEVEL_SHOWN` with a final
        `...(+N)` overflow entry.
    Caller (typically `tool_project_tree`) is responsible for joining
    / wrapping the entries for display — they are kept as a list so
    the join can preserve entry boundaries when wrapping."""
    from collections import OrderedDict

    records = _file_decl_records(lean_path)
    if not records:
        return ""
    buckets: "OrderedDict[str, list[dict]]" = OrderedDict()
    for record in records:
        short = _strip_project_prefix(record["name"])
        prefix = short.rsplit(".", 1)[0] if "." in short else ""
        buckets.setdefault(prefix, []).append({**record, "short": short})

    entries: list[str] = []
    for prefix, members in buckets.items():
        if prefix and len(members) >= _COLLAPSE_PREFIX_THRESHOLD:
            sample_suffixes = [
                member["short"].rsplit(".", 1)[-1] for member in members[:3]
            ]
            entries.append(
                f"{prefix}.* ({len(members)} decls, e.g. "
                f"{', '.join(sample_suffixes)})"
            )
            continue
        for record in members:
            if record["kw"] == "inductive" and record["ctors"]:
                shown_ctors = record["ctors"][:_MAX_CTORS_SHOWN]
                more = len(record["ctors"]) - len(shown_ctors)
                suffix = f", ...(+{more})" if more > 0 else ""
                entries.append(f"{record['short']} ({', '.join(shown_ctors)}{suffix})")
            else:
                entries.append(record["short"])
    shown = entries[:_MAX_TOPLEVEL_SHOWN]
    overflow = len(entries) - len(shown)
    if overflow > 0:
        shown = shown + [f"...(+{overflow})"]
    return shown


def tool_project_tree(forbidden_substrings: tuple[str, ...]) -> str:
    """List the LeanDBProof Lean modules whose relative path does not
    match any of `forbidden_substrings` (case-insensitive substring on
    the lowercased relative path). Each emitted path is the exact
    `file_path` string the lean_* tools expect, followed by an indented
    one-line declaration summary of the file (see `_file_decl_summary`):
    `LeanDBProof.` namespace stripped, sibling families collapsed to
    `Prefix.*`, inductive types shown as `Type (ctor, ctor, …)`. The
    intent is a navigation hint — agent should see which module owns
    which concept at a glance — not a full surface dump (use
    `lean_file_outline` for that).

    Forbidden entries are **silently omitted** — not labelled — so the
    agent never even learns those files exist. The same guard blocks
    tool calls that try to reach them by any other route. A whole
    directory is hidden if its own relative path matches; otherwise
    each file inside is checked individually (so e.g. a single
    `PropertySkeleton/Raw/Decomp.lean` can be visible while
    `PropertySkeleton/Raw/HOE.lean` is not)."""

    def is_forbidden(relative_path: str) -> bool:
        lowered = relative_path.lower()
        return any(sub in lowered for sub in forbidden_substrings)

    paths: list[str] = []
    for entry in sorted(LEANDB_SOURCE.iterdir()):
        entry_rel = str(entry.relative_to(LEANDB_ROOT))
        if entry.is_dir():
            if is_forbidden(entry_rel):
                continue
            for lean_file in sorted(entry.glob("*.lean")):
                rel = str(lean_file.relative_to(LEANDB_ROOT))
                if not is_forbidden(rel):
                    paths.append(rel)
        elif entry.suffix == ".lean":
            if not is_forbidden(entry_rel):
                paths.append(entry_rel)

    lines = [
        (
            "Lean modules. Pass each path below verbatim as the `file_path`"
            " argument of the lean_* tools (already relative to the project)."
        ),
        (
            "Each path is followed by a declaration summary as a navigation"
            " hint: `LeanDBProof.` is stripped, sibling families collapse to"
            " `Prefix.*`, inductive types render as `Type (ctor, ctor, …)`."
            " For the full list with types and line numbers, call"
            " `lean_file_outline` on the file you want."
        ),
        "",
    ]
    wrap_width = _project_tree_wrap_width()
    for rel in paths:
        lines.append(f"  {rel}")
        entries = _file_decl_summary(LEANDB_ROOT / rel)
        if entries:
            lines.append(_wrap_entries(entries, width=wrap_width, indent="      "))
        else:
            lines.append("      (no top-level declarations parsed)")
    lines.append("")
    lines.append(f"({len(paths)} module(s) shown)")
    return "\n".join(lines)


_LINE_COMMENT = re.compile(r"--[^\n]*")
_BLOCK_COMMENT = re.compile(r"/-.*?-/", re.DOTALL)
_BANNED_TOKEN = re.compile(r"\b(sorry|admit|axiom|opaque|constant|native_decide)\b")


def _scan_banned_tokens(code: str) -> list[str]:
    """Banned proof-bypass tokens in `code`, ignoring Lean comments."""
    code_without_comments = _LINE_COMMENT.sub("", _BLOCK_COMMENT.sub("", code))
    return sorted(set(_BANNED_TOKEN.findall(code_without_comments)))


def verify_lean(code: str, scratch_file: Path, timeout: int = 220) -> dict:
    """Write `code` to `scratch_file` (a unique path inside the
    LeanDBProof project) and elaborate it with `lake env lean`. Returns a
    verdict dict. `scratch_file` is per-run so concurrent trials don't
    clobber each other."""
    if not code.strip():
        return {
            "ok": False,
            "elaborates": False,
            "return_code": None,
            "sorry_or_banned": True,
            "banned_tokens": [],
            "lean_log": "ERROR: empty submission",
            "elapsed_seconds": 0.0,
        }
    scratch_file.write_text(code)
    start_time = time.time()
    try:
        completed_process = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "maxHeartbeats=1000000",
                scratch_file.name,
            ],
            cwd=str(LEANDB_ROOT),
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        combined_output = (completed_process.stdout or "") + (
            completed_process.stderr or ""
        )
        return_code = completed_process.returncode
    except subprocess.TimeoutExpired:
        combined_output = f"TIMEOUT after {timeout}s"
        return_code = -1
    elapsed_seconds = time.time() - start_time
    elaborates = return_code == 0 and "error:" not in combined_output.lower()
    banned_tokens = _scan_banned_tokens(code)
    log_has_sorry = (
        "uses 'sorry'" in combined_output or "uses `sorry`" in combined_output
    )
    return {
        "ok": elaborates and not banned_tokens and not log_has_sorry,
        "elaborates": elaborates,
        "return_code": return_code,
        "sorry_or_banned": bool(banned_tokens) or log_has_sorry,
        "banned_tokens": banned_tokens,
        "lean_log": combined_output,
        "elapsed_seconds": round(elapsed_seconds, 2),
    }


async def tool_submit_proof(
    arguments: dict, output_cap: int, scratch_file: Path
) -> tuple[str, dict]:
    """Verify a final submission with `lake env lean` and format the
    verdict. A truthy `verdict["ok"]` ends the agent loop."""
    code = str(arguments.get("lean_code", ""))
    verdict = await asyncio.to_thread(verify_lean, code, scratch_file)
    if verdict["ok"]:
        message = (
            "PROOF ACCEPTED: `lake env lean` elaborated with no "
            "errors, no sorry, no banned tokens."
        )
    else:
        message = (
            "PROOF REJECTED.\n"
            f"  elaborates      = {verdict['elaborates']}\n"
            f"  sorry_or_banned = {verdict['sorry_or_banned']}\n"
            f"  banned_tokens   = {verdict['banned_tokens']}\n"
            "--- lean log ---\n" + verdict["lean_log"][:output_cap]
        )
    return message, verdict


CUSTOM_TOOLS: list[dict] = [
    {
        "type": "function",
        "name": "project_tree",
        "description": (
            "List the LeanDBProof Lean modules with the exact `file_path` "
            "string to pass to the lean_* tools. Call this first to "
            "orient yourself."
        ),
        "parameters": {"type": "object", "properties": {}, "required": []},
    },
    {
        "type": "function",
        "name": "submit_proof",
        "description": (
            "Submit the final Lean source. It is checked with "
            "`lake env lean`; it must elaborate with no errors, no "
            "`sorry`, and no banned tokens. Include every needed "
            "`import`."
        ),
        "parameters": {
            "type": "object",
            "properties": {
                "lean_code": {"type": "string", "description": "complete Lean source"},
            },
            "required": ["lean_code"],
        },
    },
]


def mcp_tool_to_openai(mcp_tool: Any) -> dict:
    """Convert one MCP tool descriptor to an OpenAI Responses-API
    function-tool schema."""
    parameters_schema = dict(getattr(mcp_tool, "inputSchema", None) or {})
    parameters_schema.setdefault("type", "object")
    parameters_schema.setdefault("properties", {})
    return {
        "type": "function",
        "name": mcp_tool.name,
        "description": (mcp_tool.description or mcp_tool.name)[:1024],
        "parameters": parameters_schema,
    }


def _serialized_contains_forbidden(
    obj: Any, forbidden_substrings: tuple[str, ...]
) -> bool:
    """True if `obj` serialized as JSON text contains any forbidden
    substring (case-insensitive). Used to decide whether a list element
    in an MCP tool result should be dropped before the agent sees it."""
    text = obj if isinstance(obj, str) else json.dumps(obj, ensure_ascii=False)
    lowered = text.lower()
    return any(sub in lowered for sub in forbidden_substrings)


def _scrub_forbidden_list_elements(
    obj: Any, forbidden_substrings: tuple[str, ...]
) -> tuple[Any, int]:
    """Recursively walk a JSON-shaped tree. Drop list elements whose
    serialized form contains any forbidden substring; preserve dict
    structure. Returns `(cleaned_obj, total_dropped_count)`. This is the
    output-side complement to `guard_check`: search results, diagnostic
    lists, etc. would otherwise leak forbidden file names back to the
    agent even though the underlying file is hidden from project_tree
    and unreachable via direct file_path calls."""
    if isinstance(obj, list):
        kept: list[Any] = []
        dropped = 0
        for item in obj:
            if _serialized_contains_forbidden(item, forbidden_substrings):
                dropped += 1
                continue
            sub, sub_dropped = _scrub_forbidden_list_elements(
                item, forbidden_substrings
            )
            kept.append(sub)
            dropped += sub_dropped
        return kept, dropped
    if isinstance(obj, dict):
        cleaned: dict = {}
        dropped = 0
        for key, value in obj.items():
            sub, sub_dropped = _scrub_forbidden_list_elements(
                value, forbidden_substrings
            )
            cleaned[key] = sub
            dropped += sub_dropped
        return cleaned, dropped
    return obj, 0


def _mcp_result_to_text(
    call_result: Any,
    output_cap: int,
    forbidden_substrings: tuple[str, ...],
) -> tuple[str, int]:
    """Flatten an MCP CallToolResult into capped text. If the flattened
    text parses as JSON, list elements whose serialized form contains
    any forbidden substring are dropped first (output-side guard) — so
    e.g. a `lean_local_search` hit pointing into a forbidden module
    never reaches the agent. Returns `(text, dropped_item_count)`."""
    text_parts: list[str] = []
    for content_block in getattr(call_result, "content", None) or []:
        block_text = getattr(content_block, "text", None)
        text_parts.append(block_text if block_text is not None else str(content_block))
    flattened = "\n".join(text_parts) if text_parts else "(empty result)"
    dropped = 0
    try:
        parsed = json.loads(flattened)
    except (json.JSONDecodeError, ValueError):
        parsed = None
    if parsed is not None:
        cleaned, dropped = _scrub_forbidden_list_elements(parsed, forbidden_substrings)
        if dropped:
            flattened = json.dumps(cleaned, indent=2, ensure_ascii=False)
    if len(flattened) > output_cap:
        flattened = (
            flattened[:output_cap] + f"\n... [truncated, {len(flattened)} chars total]"
        )
    return flattened, dropped


def normalise_usage(response: Any) -> dict:
    """Pull token counts off a Responses-API response, including the
    cached-input subset (needed for an accurate cost estimate)."""
    token_counts = {
        "input_tokens": 0,
        "cached_input_tokens": 0,
        "output_tokens": 0,
        "reasoning_tokens": 0,
        "total_tokens": 0,
    }
    usage = getattr(response, "usage", None)
    if usage is None:
        return token_counts
    token_counts["input_tokens"] = int(getattr(usage, "input_tokens", 0) or 0)
    token_counts["output_tokens"] = int(getattr(usage, "output_tokens", 0) or 0)
    token_counts["total_tokens"] = int(getattr(usage, "total_tokens", 0) or 0)
    input_token_details = getattr(usage, "input_tokens_details", None)
    if input_token_details is not None:
        token_counts["cached_input_tokens"] = int(
            getattr(input_token_details, "cached_tokens", 0) or 0
        )
    output_token_details = getattr(usage, "output_tokens_details", None)
    if output_token_details is not None:
        token_counts["reasoning_tokens"] = int(
            getattr(output_token_details, "reasoning_tokens", 0) or 0
        )
    return token_counts


def estimate_cost_usd(totals: dict, model: str) -> float | None:
    """Estimate USD cost from accumulated token counts. Cached input is
    billed at the cheaper cached rate; the rest of the input at the full
    rate; `output_tokens` (reasoning included) at the output rate.
    Returns None when `model` has no entry in `MODEL_PRICING`."""
    rates = MODEL_PRICING.get(model)
    if rates is None:
        return None
    cached_input = totals.get("cached_input_tokens", 0)
    uncached_input = max(totals["input_tokens"] - cached_input, 0)
    cost = (
        uncached_input * rates["input"]
        + cached_input * rates["cached_input"]
        + totals["output_tokens"] * rates["output"]
    ) / 1_000_000
    return round(cost, 4)


def _truncate_arguments(arguments: dict) -> dict:
    """Shorten long string arguments for the transcript record."""
    truncated: dict[str, Any] = {}
    for argument_name, argument_value in arguments.items():
        if isinstance(argument_value, str) and len(argument_value) > 600:
            truncated[argument_name] = (
                argument_value[:600] + f"... [{len(argument_value)} chars]"
            )
        else:
            truncated[argument_name] = argument_value
    return truncated


async def dispatch_tool(
    tool_name: str,
    arguments: dict,
    *,
    session: Any,
    mcp_tool_names: set[str],
    output_cap: int,
    guard_log: list[dict],
    forbidden_substrings: tuple[str, ...],
    scratch_file: Path,
) -> tuple[str, dict | None]:
    """Execute one tool call. Returns `(tool_output, submit_verdict)`;
    `submit_verdict` is non-None only for a `submit_proof` call.

    `forbidden_substrings` parameterises both the access guard and the
    `project_tree` listing so the same dispatcher serves any mode
    (POC / baseline / guide / template_bundle) with different scopes."""
    rejection = guard_check(tool_name, arguments, forbidden_substrings)
    if rejection is not None:
        message, matched = rejection
        guard_log.append(
            {
                "tool": tool_name,
                "args": _truncate_arguments(arguments),
                "matched_substring": matched,
                "rejection": message,
            }
        )
        return message, None

    if tool_name == "project_tree":
        return tool_project_tree(forbidden_substrings), None

    if tool_name == "submit_proof":
        return await tool_submit_proof(arguments, output_cap, scratch_file)

    if tool_name in mcp_tool_names:
        try:
            call_result = await session.call_tool(
                tool_name, arguments, read_timeout_seconds=timedelta(seconds=240)
            )
        except Exception as error:  # noqa: BLE001
            return f"ERROR calling {tool_name}: {type(error).__name__}: {error}", None
        text, dropped_items = _mcp_result_to_text(
            call_result, output_cap, forbidden_substrings
        )
        if dropped_items:
            guard_log.append(
                {
                    "tool": tool_name,
                    "args": _truncate_arguments(arguments),
                    "matched_substring": "<output filter>",
                    "rejection": (
                        f"silently dropped {dropped_items} item(s) from result "
                        f"whose serialized form matched forbidden_substrings "
                        f"(agent did not see them)"
                    ),
                }
            )
        return text, None

    return f"ERROR: unknown tool {tool_name!r}", None


def _dry_run_report(mcp_tools: list, run_dir: Path) -> None:
    guard_test_cases = [
        (
            "lean_file_outline",
            {"file_path": "LeanDBProof/Corollary/Raw/Decomp/Max.lean"},
        ),
        ("lean_file_outline", {"file_path": "LeanDBProof/Basic.lean"}),
        ("lean_leansearch", {"query": "groupBy corollary answer"}),
        ("submit_proof", {"lean_code": "import LeanDBProof\n-- draft"}),
    ]
    print("\n[guard] self-test (POC default scope: ('corollary',)):")
    for tool_name, test_arguments in guard_test_cases:
        blocked = guard_check(tool_name, test_arguments, ("corollary",)) is not None
        verdict_label = "BLOCKED" if blocked else "allowed"
        print(f"  {verdict_label:8s} {tool_name}({json.dumps(test_arguments)})")
    print("\n[project_tree] (POC default scope):")
    print(tool_project_tree(("corollary",)))
    (run_dir / "dry_run.json").write_text(
        json.dumps(
            {
                "mcp_tools": sorted(tool.name for tool in mcp_tools),
                "custom_tools": [tool["name"] for tool in CUSTOM_TOOLS],
            },
            indent=2,
        )
        + "\n"
    )
    print(f"\n[dry-run] wiring OK — wrote {run_dir / 'dry_run.json'}")


async def _agent_loop(
    *,
    task_prompt: str,
    system_prompt: str,
    config: RunConfig,
    run_dir: Path,
    session: Any,
    mcp_tool_names: set[str],
    tool_schemas: list[dict],
) -> dict:
    from openai import OpenAI

    from . import step_ui

    client = OpenAI(api_key=load_openai_key(), timeout=180.0, max_retries=2)
    use_reasoning = config.model in REASONING_MODELS
    if config.show_reasoning and not use_reasoning:
        print(
            f"[warn] --show-reasoning has no effect: model "
            f"{config.model!r} is not in REASONING_MODELS; the API will "
            "not return reasoning summaries.",
            flush=True,
        )

    tag = f"[{config.log_tag}] " if config.log_tag else ""
    scratch_file = _scratch_lean_file()

    transcript: list[dict] = []
    guard_log: list[dict] = []
    proof_attempts: list[dict] = []
    totals = {
        "input_tokens": 0,
        "cached_input_tokens": 0,
        "output_tokens": 0,
        "reasoning_tokens": 0,
        "total_tokens": 0,
        "llm_seconds": 0.0,
    }
    input_items: list[dict] = [{"role": "user", "content": task_prompt}]
    previous_response_id: str | None = None
    status = "max_turns_exhausted"
    final_proof: str | None = None
    last_code: dict | None = None
    nudged = False
    submit_attempted = False
    running_cost: float | None = None

    run_start = time.time()
    proceed = True
    if config.step:
        step_ui.print_initial_prompt(system_prompt, task_prompt)
        proceed = await step_ui.confirm_start()
        if not proceed:
            status = "stopped_before_start"
    for turn in range(config.max_turns):
        if not proceed:
            break
        request_params: dict[str, Any] = dict(
            model=config.model,
            input=input_items,
            tools=tool_schemas,
            instructions=system_prompt,
            max_output_tokens=config.max_tokens,
            store=True,
        )
        if previous_response_id is not None:
            request_params["previous_response_id"] = previous_response_id
        if use_reasoning:
            reasoning_params: dict[str, Any] = {"effort": config.reasoning_effort}
            if config.show_reasoning:
                reasoning_params["summary"] = "auto"
            request_params["reasoning"] = reasoning_params

        llm_call_start = time.perf_counter()
        try:
            with step_ui.status(f"LLM thinking… (turn {turn})", active=config.step):
                response = await asyncio.to_thread(
                    client.responses.create, **request_params
                )
        except Exception as error:  # noqa: BLE001
            status = f"llm_error: {type(error).__name__}: {error}"
            print(f"{tag}[turn {turn}] LLM ERROR: {error}", flush=True)
            break
        llm_seconds = time.perf_counter() - llm_call_start
        previous_response_id = response.id

        usage = normalise_usage(response)
        for token_field in (
            "input_tokens",
            "cached_input_tokens",
            "output_tokens",
            "reasoning_tokens",
            "total_tokens",
        ):
            totals[token_field] += usage[token_field]
        totals["llm_seconds"] += llm_seconds
        running_cost = estimate_cost_usd(totals, config.model)

        function_calls = [
            output_item
            for output_item in response.output
            if getattr(output_item, "type", "") == "function_call"
        ]
        assistant_text = (response.output_text or "").strip()
        reasoning_summary_parts: list[str] = []
        for output_item in response.output:
            if getattr(output_item, "type", "") == "reasoning":
                for summary_block in getattr(output_item, "summary", None) or []:
                    summary_text = getattr(summary_block, "text", None)
                    if summary_text:
                        reasoning_summary_parts.append(summary_text)
        reasoning_summary = "\n\n".join(reasoning_summary_parts)
        turn_record: dict[str, Any] = {
            "turn": turn,
            "llm_seconds": round(llm_seconds, 2),
            "usage": usage,
            "assistant_text": assistant_text[:4000],
            "tool_calls": [],
        }
        if config.show_reasoning:
            turn_record["reasoning_summary"] = reasoning_summary
        if not config.step:
            cost_label = f"${running_cost:.4f}" if running_cost is not None else "n/a"
            print(
                f"{tag}[turn {turn}] {llm_seconds:.1f}s  "
                f"this-turn tokens in/out/reasoning="
                f"{usage['input_tokens']}/{usage['output_tokens']}/"
                f"{usage['reasoning_tokens']}  "
                f"cumulative cost≈{cost_label}  "
                f"calls={len(function_calls)}",
                flush=True,
            )

        turn_call_log: list[dict] = []

        if not function_calls:
            transcript.append(turn_record)
            will_nudge = not nudged
            if config.step:
                step_ui.print_turn_report(
                    turn_record, turn_call_log, totals, running_cost
                )
                if will_nudge and not await step_ui.confirm_continue():
                    status = "stopped_by_user"
                    break
            if will_nudge:
                nudged = True
                input_items = [
                    {
                        "role": "user",
                        "content": (
                            "You have not called submit_proof yet. "
                            "Continue: finish and submit the proof, "
                            "or state precisely what blocks you."
                        ),
                    }
                ]
                continue
            status = "stopped_without_submit"
            break

        input_items = []
        proof_accepted = False
        for function_call in function_calls:
            try:
                call_arguments = json.loads(function_call.arguments or "{}")
            except json.JSONDecodeError:
                call_arguments = {}
            code_text = call_arguments.get("lean_code") or call_arguments.get("code")
            if isinstance(code_text, str) and code_text.strip():
                last_code = {
                    "turn": turn,
                    "tool": function_call.name,
                    "code": code_text,
                }
            tool_status_message = f"tool: {function_call.name}"
            if function_call.name == "submit_proof":
                tool_status_message += " (lake env lean — verifying)"
            with step_ui.status(tool_status_message, active=config.step):
                tool_output, verdict = await dispatch_tool(
                    function_call.name,
                    call_arguments,
                    session=session,
                    mcp_tool_names=mcp_tool_names,
                    output_cap=config.tool_output_cap,
                    guard_log=guard_log,
                    forbidden_substrings=config.forbidden_substrings,
                    scratch_file=scratch_file,
                )
            turn_record["tool_calls"].append(
                {
                    "name": function_call.name,
                    "args": _truncate_arguments(call_arguments),
                    "output_preview": tool_output[:1200],
                }
            )
            turn_call_log.append(
                {
                    "name": function_call.name,
                    "args": call_arguments,
                    "output": tool_output,
                }
            )
            if not config.step:
                print(
                    f"{tag}          tool {function_call.name} "
                    f"-> {len(tool_output)} chars",
                    flush=True,
                )
            input_items.append(
                {
                    "type": "function_call_output",
                    "call_id": function_call.call_id,
                    "output": tool_output,
                }
            )
            if verdict is not None:
                submit_attempted = True
                proof_attempts.append(
                    {
                        "turn": turn,
                        "lean_code": str(call_arguments.get("lean_code", "")),
                        **verdict,
                    }
                )
                if verdict["ok"]:
                    proof_accepted = True
                    final_proof = str(call_arguments.get("lean_code", ""))

        turns_left = config.max_turns - turn - 1
        if not submit_attempted and 0 < turns_left <= SUBMIT_REMINDER_TURNS:
            input_items.append(
                {
                    "role": "user",
                    "content": (
                        f"REMINDER: only {turns_left} turn(s) remain and "
                        "you have NOT called submit_proof. If your most "
                        "recent code elaborated with no errors and no "
                        "sorry, call submit_proof now with that exact "
                        "source. Exploring further without submitting "
                        "wastes the run."
                    ),
                }
            )

        transcript.append(turn_record)
        if config.step:
            step_ui.print_turn_report(turn_record, turn_call_log, totals, running_cost)
            if not proof_accepted and not await step_ui.confirm_continue():
                status = "stopped_by_user"
                break
        if proof_accepted:
            status = "success"
            break

    wall_seconds = time.time() - run_start
    summary = {
        "task": config.task_label,
        "status": status,
        "model": config.model,
        "reasoning_effort": config.reasoning_effort if use_reasoning else None,
        "turns": len(transcript),
        "max_turns": config.max_turns,
        "wall_seconds": round(wall_seconds, 1),
        "totals": {
            "input_tokens": totals["input_tokens"],
            "cached_input_tokens": totals["cached_input_tokens"],
            "output_tokens": totals["output_tokens"],
            "reasoning_tokens": totals["reasoning_tokens"],
            "total_tokens": totals["total_tokens"],
            "llm_seconds": round(totals["llm_seconds"], 1),
        },
        "cost_usd": estimate_cost_usd(totals, config.model),
        "guard_blocks": len(guard_log),
        "proof_submitted": submit_attempted,
        "proof_saved": final_proof is not None,
        "last_code_turn": last_code["turn"] if last_code else None,
        "last_code_tool": last_code["tool"] if last_code else None,
    }
    (run_dir / "transcript.json").write_text(
        json.dumps(transcript, indent=2, ensure_ascii=False) + "\n"
    )
    (run_dir / "guard_log.json").write_text(
        json.dumps(guard_log, indent=2, ensure_ascii=False) + "\n"
    )
    (run_dir / "attempts.json").write_text(
        json.dumps(proof_attempts, indent=2, ensure_ascii=False) + "\n"
    )
    (run_dir / "summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n"
    )
    if final_proof is not None:
        (run_dir / "proof.lean").write_text(final_proof)
    if last_code is not None:
        (run_dir / "last_code.lean").write_text(last_code["code"])
    if scratch_file.exists():
        scratch_file.unlink()

    if tag:
        last = "last_code.lean" if last_code is not None else "no code"
        print(
            f"{tag}done — status={status} turns={len(transcript)} "
            f"cost≈${summary['cost_usd']:.4f} ({last}) -> {run_dir}",
            flush=True,
        )
    else:
        print("\n=== summary ===")
        print(json.dumps(summary, indent=2))
        print(f"artifacts: {run_dir}")
        if last_code is not None:
            print(
                f"\n=== last code (turn {last_code['turn']}, "
                f"via {last_code['tool']}) ==="
            )
            print(last_code["code"])
        else:
            print("\n=== last code: none (agent produced no Lean source) ===")
    return summary


@asynccontextmanager
async def _mcp_session(run_dir: Path, log_tag: str = ""):
    """Spawn `uvx lean-lsp-mcp` over stdio (with stderr redirected to
    `run_dir/mcp_server.log`), initialise the session, and yield
    `(session, mcp_tools, mcp_tool_names)`. Shared between `run_agent`
    (live runs) and `_dry_run` (no-LLM wiring check)."""
    tag = f"[{log_tag}] " if log_tag else ""
    try:
        from mcp import ClientSession, StdioServerParameters
        from mcp.client.stdio import stdio_client
    except ImportError:
        raise SystemExit("the `mcp` package is required: pip install mcp")

    server_env = dict(os.environ)
    server_env.setdefault("COLUMNS", "200")
    server_env.setdefault("NO_COLOR", "1")
    server_params = StdioServerParameters(
        command="uvx",
        args=["--from", "lean-lsp-mcp==0.33.0", "lean-lsp-mcp"],
        env=server_env,
        cwd=str(LEANDB_ROOT),
    )
    mcp_log_path = run_dir / "mcp_server.log"
    print(
        f"{tag}[mcp] starting `uvx lean-lsp-mcp` (cwd={LEANDB_ROOT}); "
        f"server stderr -> {mcp_log_path}",
        flush=True,
    )
    with open(mcp_log_path, "w", encoding="utf-8") as mcp_log:
        async with stdio_client(server_params, errlog=mcp_log) as (
            read_stream,
            write_stream,
        ):
            async with ClientSession(read_stream, write_stream) as session:
                await session.initialize()
                list_tools_result = await session.list_tools()
                mcp_tools = list(list_tools_result.tools)
                mcp_tool_names = {tool.name for tool in mcp_tools}
                print(
                    f"{tag}[mcp] connected — {len(mcp_tools)} tools: "
                    f"{', '.join(sorted(mcp_tool_names))}",
                    flush=True,
                )
                yield session, mcp_tools, mcp_tool_names


async def run_agent(
    *,
    task_prompt: str,
    system_prompt: str,
    run_dir: Path,
    config: RunConfig,
) -> dict:
    """Run one agent task end-to-end. Spawns the MCP server, drives
    `_agent_loop` with the given prompts, writes artifacts into
    `run_dir`, and returns the summary dict. The caller (CLI or
    per-triplet runner) owns `run_dir` creation and decides what to do
    with the summary (exit code, aggregation, etc.).

    `--dry-run` is handled separately by `_dry_run`; this function
    always performs a live run."""
    async with _mcp_session(run_dir, config.log_tag) as (
        session,
        mcp_tools,
        mcp_tool_names,
    ):
        tool_schemas = CUSTOM_TOOLS + [mcp_tool_to_openai(tool) for tool in mcp_tools]
        return await _agent_loop(
            task_prompt=task_prompt,
            system_prompt=system_prompt,
            config=config,
            run_dir=run_dir,
            session=session,
            mcp_tool_names=mcp_tool_names,
            tool_schemas=tool_schemas,
        )


async def _dry_run(run_dir: Path) -> int:
    """Check the MCP server, Lean language server, and scope guard without a model."""
    async with _mcp_session(run_dir) as (session, mcp_tools, _names):
        outline = await session.call_tool(
            "lean_file_outline",
            {"file_path": "LeanDBProof/PropertySkeleton/Bundle/HOE.lean", "max_declarations": 2},
            read_timeout_seconds=timedelta(seconds=120),
        )
        if outline.isError:
            raise RuntimeError(f"Lean could not outline the HOE template. See {run_dir / 'mcp_server.log'}")
        print("[mcp] Lean outlined the HOE template", flush=True)
        _dry_run_report(mcp_tools, run_dir)
    return 0


def load_openai_key() -> str:
    api_key = os.environ.get("OPENAI_API_KEY")
    if api_key:
        return api_key.strip()
    if OPENAI_KEY_FILE.exists():
        return OPENAI_KEY_FILE.read_text().strip()
    raise SystemExit(f"No OpenAI key (set $OPENAI_API_KEY or create {OPENAI_KEY_FILE})")


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--model", default="gpt-5.5", help="OpenAI model (default: gpt-5.5)"
    )
    parser.add_argument(
        "--reasoning-effort",
        default="medium",
        choices=["minimal", "low", "medium", "high"],
    )
    parser.add_argument(
        "--max-turns",
        type=int,
        default=24,
        help="max agent turns / LLM calls (default: 24)",
    )
    parser.add_argument(
        "--max-tokens", type=int, default=65536, help="max output tokens per turn"
    )
    parser.add_argument(
        "--tool-output-cap",
        type=int,
        default=16000,
        help="max chars of any single tool result fed back to the model",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="connect to the MCP server, list tools, run the guard "
        "self-test, then exit — no LLM calls, no cost",
    )
    parser.add_argument(
        "--step",
        action="store_true",
        help="step mode: after each turn print a full report and ask "
        "before continuing to the next turn",
    )
    parser.add_argument(
        "--show-reasoning",
        action="store_true",
        help="ask the model to include a summary of its reasoning in "
        "each response (reasoning models only; costs extra output "
        "tokens). The text is saved to transcript.json and shown in "
        "--step boxes.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="run output dir (default: result/run-<ts>)",
    )
    args = parser.parse_args()

    if not LEANDB_SOURCE.is_dir():
        raise SystemExit(f"LeanDBProof source not found at {LEANDB_SOURCE}")

    run_dir = args.output or (RESULT_ROOT / f"run-{datetime.now():%Y%m%d-%H%M%S}")
    run_dir.mkdir(parents=True, exist_ok=True)
    print(f"run dir : {run_dir}")
    print(f"mode    : {'DRY-RUN (no LLM)' if args.dry_run else 'LIVE'}")
    if not args.dry_run:
        print(
            f"model   : {args.model} "
            f"(reasoning effort={args.reasoning_effort}, "
            f"max-turns={args.max_turns})"
        )

    try:
        if args.dry_run:
            return asyncio.run(_dry_run(run_dir))
        config = RunConfig(
            model=args.model,
            reasoning_effort=args.reasoning_effort,
            max_turns=args.max_turns,
            max_tokens=args.max_tokens,
            tool_output_cap=args.tool_output_cap,
            step=args.step,
            show_reasoning=args.show_reasoning,
        )
        summary = asyncio.run(
            run_agent(
                task_prompt=TASK_PROMPT,
                system_prompt=SYSTEM_PROMPT,
                run_dir=run_dir,
                config=config,
            )
        )
        return 0 if summary["status"] == "success" else 1
    except KeyboardInterrupt:
        print("\ninterrupted")
        return 130


if __name__ == "__main__":
    sys.exit(main())
