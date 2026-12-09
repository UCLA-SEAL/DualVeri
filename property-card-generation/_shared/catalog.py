"""Persistent catalog store for agentic-PBT.

All statuses are recorded (accepted, rejected_failing, rejected_duplicate, syntax_error).
Schema is interface-compatible with C2Agent/step1 output:
  PS2: name, builtin_call, udf_lambda, input_type, output_type, origin
  PS4: aggregator, recombine, relation
"""

import json
import time
from pathlib import Path


def _path(ps_dir: Path) -> Path:
    return ps_dir / "catalog.json"


def _lessons_path(ps_dir: Path) -> Path:
    return ps_dir / "lessons.json"


def _attempted_path(ps_dir: Path) -> Path:
    return ps_dir / "attempted.json"


# ── catalog ──────────────────────────────────────────────────────────────────

def load_catalog(ps_dir: Path) -> list[dict]:
    p = _path(ps_dir)
    if not p.exists():
        return []
    return json.loads(p.read_text())


def save_catalog(ps_dir: Path, catalog: list[dict]) -> None:
    _path(ps_dir).write_text(json.dumps(catalog, indent=2))


def append_to_catalog(ps_dir: Path, entry: dict) -> None:
    """Append entry. If name already present, overwrite with latest status."""
    catalog = load_catalog(ps_dir)
    names = {e["name"]: i for i, e in enumerate(catalog)}
    if entry["name"] in names:
        catalog[names[entry["name"]]] = entry
    else:
        catalog.append(entry)
    save_catalog(ps_dir, catalog)


def catalog_names(ps_dir: Path) -> set[str]:
    return {e["name"] for e in load_catalog(ps_dir)}


# ── lessons ───────────────────────────────────────────────────────────────────

def load_lessons(ps_dir: Path) -> list[dict]:
    p = _lessons_path(ps_dir)
    return json.loads(p.read_text()) if p.exists() else []


def append_lesson(ps_dir: Path, lesson: dict) -> None:
    lessons = load_lessons(ps_dir)
    lessons.append(lesson)
    _lessons_path(ps_dir).write_text(json.dumps(lessons, indent=2))


# ── attempted ─────────────────────────────────────────────────────────────────

def load_attempted(ps_dir: Path) -> list[str]:
    p = _attempted_path(ps_dir)
    return json.loads(p.read_text()) if p.exists() else []


def record_attempted(ps_dir: Path, name: str) -> None:
    attempted = load_attempted(ps_dir)
    if name not in attempted:
        attempted.append(name)
        _attempted_path(ps_dir).write_text(json.dumps(attempted, indent=2))


# ── helpers ───────────────────────────────────────────────────────────────────

def format_lessons_for_prompt(lessons: list[dict], ps_family: str) -> str:
    """Return a compact lesson text for injection into prompts."""
    general = [l for l in lessons if l.get("scope") == "general"]
    specific = [l for l in lessons if l.get("scope") != "general"]

    def _fmt(ls: list[dict]) -> str:
        if not ls:
            return "None."
        parts = []
        for l in ls:
            header = f"Round {l.get('round', '?')}"
            if l.get("name"):
                header += f" — {l['name']}"
            parts.append(f"{header}\n{l.get('failure_summary', '')}")
        return "\n\n".join(parts)

    return (
        f"### General lessons (apply to all {ps_family} properties)\n{_fmt(general)}\n\n"
        f"### Property-specific lessons\n{_fmt(specific)}"
    )
