"""
run_v2.py — B1 / B2 with per-baseline history to reduce duplicates.

New vs run_pilot.py:
  • Rolling catalog (JSON) tracks generated property name+statement per baseline.
  • History injected into every LLM prompt so the model avoids duplicates.
  • Separate catalogs: results/b1_v2_catalog.json, results/b2_v2_catalog.json.
  • Outputs to results/b1_plan_55_medium_v2/, results/b2_plan_55_medium_v2/.
  • run_pilot.py and all existing results are untouched.
  • B2 example code does NOT count toward history (clean separation).

Usage:
  python run_v2.py --baseline B1 --trials 100
  python run_v2.py --baseline B2 --trials 100
  python run_v2.py --baseline B1 --trials 2   # smoke test
"""

import argparse
import json
import re
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent / "src"))

from examples import examples_as_block
from llm import call_llm
from logger import ResultLogger, make_record
from prompts import (
    PLAN_SYSTEM_PROMPT,
    SYSTEM_PROMPT,
    TASK_BOUNDARY,
    _PLAN_TASK_BOUNDARY,
    baseline2_prompt,
    baseline2_plan_prompt,
    coding_prompt,
)
from runner import extract_code, RunResult

# Run tests in the pyspark conda env where Java is available.
_PYSPARK_PYTHON = __import__("os").environ.get("PYSPARK_PYTHON", "python")

def run_generated_test(code: str, timeout: int = 120) -> RunResult:
    import ast, subprocess, tempfile
    from pathlib import Path as _Path

    code = code.strip()
    result: RunResult = {
        "code": code, "syntax_ok": False, "import_ok": False,
        "runtime_ok": False, "failure_type": "", "error_msg": "",
    }
    try:
        compile(code, "<generated>", "exec")
        result["syntax_ok"] = True
    except SyntaxError as exc:
        result["failure_type"] = "syntax"
        result["error_msg"] = str(exc)
        return result

    # Find test_ functions and add harness
    try:
        tree = ast.parse(code)
        test_names = [n.name for n in ast.walk(tree)
                      if isinstance(n, ast.FunctionDef) and n.name.startswith("test_")]
    except Exception:
        test_names = []
    calls = "\n".join(f"        {n}()" for n in test_names) or "        pass"
    harness = (
        "\nif __name__ == '__main__':\n"
        "    import sys\n"
        "    try:\n"
        f"{calls}\n"
        "        print('ALL PASSED'); sys.exit(0)\n"
        "    except Exception:\n"
        "        import traceback; traceback.print_exc(); sys.exit(1)\n"
    )
    with tempfile.NamedTemporaryFile(suffix=".py", mode="w", delete=False, dir="/tmp") as f:
        f.write(code + "\n" + harness)
        tmp_path = _Path(f.name)
    try:
        proc = subprocess.run(
            [_PYSPARK_PYTHON, str(tmp_path)],
            capture_output=True, text=True, timeout=timeout,
        )
        combined = proc.stderr + proc.stdout
        if proc.returncode == 0:
            result["import_ok"] = True
            result["runtime_ok"] = True
        else:
            first_500 = combined[:500]
            if "ModuleNotFoundError" in first_500 or (
                "ImportError" in first_500
                and "hypothesis" not in first_500.lower()
                and "Falsifying" not in combined
            ):
                result["failure_type"] = "import"
            else:
                result["import_ok"] = True
                result["failure_type"] = "runtime"
            result["error_msg"] = combined[-2000:]
    except subprocess.TimeoutExpired:
        result["import_ok"] = True
        result["failure_type"] = "runtime"
        result["error_msg"] = f"Timeout after {timeout}s"
    finally:
        tmp_path.unlink(missing_ok=True)
    return result

# ---------------------------------------------------------------------------
# Paths
# ---------------------------------------------------------------------------

_C1 = Path(__file__).parent
_RESULTS = _C1 / "results"

_CATALOG_PATHS = {
    "B1": _RESULTS / "b1_dedup_catalog.json",
    "B2": _RESULTS / "b2_dedup_catalog.json",
}
_OUT_STEMS = {
    "B1": "b1_plan_55_medium_dedup",
    "B2": "b2_plan_55_medium_dedup",
}

MODEL = "gpt-5.5"
REASONING_EFFORT = "medium"

# ---------------------------------------------------------------------------
# Catalog helpers
# ---------------------------------------------------------------------------

def load_catalog(baseline: str) -> list[dict]:
    p = _CATALOG_PATHS[baseline]
    if not p.exists():
        return []
    return json.loads(p.read_text())


def save_catalog(baseline: str, catalog: list[dict]) -> None:
    _CATALOG_PATHS[baseline].write_text(json.dumps(catalog, indent=2))


def append_catalog(baseline: str, entry: dict) -> None:
    catalog = load_catalog(baseline)
    catalog.append(entry)
    save_catalog(baseline, catalog)


# ---------------------------------------------------------------------------
# Plan field extraction
# ---------------------------------------------------------------------------

def _extract_plan_field(plan: str, field: str) -> str:
    m = re.search(
        rf"##\s*{re.escape(field)}\s*\n(.+?)(?=\n##|\Z)", plan, re.DOTALL
    )
    return m.group(1).strip() if m else ""


# ---------------------------------------------------------------------------
# Prompt builders with history injection
# ---------------------------------------------------------------------------

_HISTORY_HEADER = """\
## Already-generated properties — do NOT duplicate any of these
{entries}

Your new property must be substantially different from all of the above.

"""

_NO_HISTORY = """\
## Already-generated properties
None yet — this is the first one.

"""


def _history_block(catalog: list[dict]) -> str:
    if not catalog:
        return _NO_HISTORY
    lines = [
        f"{i+1}. {e['name']}: {e['statement']}"
        for i, e in enumerate(catalog)
    ]
    return _HISTORY_HEADER.format(entries="\n".join(lines))


def b1_plan_prompt_v2(catalog: list[dict]) -> str:
    return _history_block(catalog) + _PLAN_TASK_BOUNDARY


def b1_direct_prompt_v2(catalog: list[dict]) -> str:
    return _history_block(catalog) + TASK_BOUNDARY


def b2_plan_prompt_v2(examples: str, catalog: list[dict]) -> str:
    # Examples preamble first, then history, then task
    from prompts import BASELINE2_PREAMBLE
    return (
        BASELINE2_PREAMBLE.format(examples=examples.strip())
        + _history_block(catalog)
        + _PLAN_TASK_BOUNDARY
    )


def b2_direct_prompt_v2(examples: str, catalog: list[dict]) -> str:
    from prompts import BASELINE2_PREAMBLE
    return (
        BASELINE2_PREAMBLE.format(examples=examples.strip())
        + _history_block(catalog)
        + TASK_BOUNDARY
    )


# ---------------------------------------------------------------------------
# LLM call with retry
# ---------------------------------------------------------------------------

def _llm_with_retry(prompt, system, model, reasoning_effort, label=""):
    raw, usage = "", {}
    for _attempt in range(3):
        raw, usage = call_llm(prompt, system=system, model=model,
                              reasoning_effort=reasoning_effort)
        if raw.strip():
            return raw, usage
        tag = f" {label}" if label else ""
        print(f"(empty response{tag}, retrying)", end=" ", flush=True)
    tag = f" {label}" if label else ""
    raise RuntimeError(f"LLM returned empty response after retries{tag}")


# ---------------------------------------------------------------------------
# Resume helpers (identical logic to run_pilot.py)
# ---------------------------------------------------------------------------

def _is_complete_record(record: dict, expected_trial: int, baseline: str) -> bool:
    if record.get("trial_id") != expected_trial:
        return False
    if record.get("baseline") != baseline or record.get("mode") != "plan":
        return False
    required = {
        "raw_response", "code", "syntax_ok", "import_ok", "runtime_ok",
        "failure_type", "error_msg", "time_trial_s", "usage_total",
        "plan_response",
    }
    return required.issubset(record)


def _load_resume_records(out_path: Path, baseline: str) -> list[dict]:
    if not out_path.exists():
        return []
    records: list[dict] = []
    valid_end = 0
    with out_path.open("rb") as f:
        while True:
            line_start = f.tell()
            raw_line = f.readline()
            if not raw_line:
                valid_end = f.tell()
                break
            if not raw_line.strip():
                valid_end = f.tell()
                continue
            try:
                record = json.loads(raw_line)
            except json.JSONDecodeError:
                valid_end = line_start
                break
            if not _is_complete_record(record, len(records), baseline):
                valid_end = line_start
                break
            records.append(record)
            valid_end = f.tell()
    if valid_end < out_path.stat().st_size:
        print(f"[{baseline}] truncating incomplete JSONL tail at trial {len(records)}")
        with out_path.open("r+b") as f:
            f.truncate(valid_end)
    return records


# ---------------------------------------------------------------------------
# Main run loop
# ---------------------------------------------------------------------------

def run_baseline_v2(
    baseline: str,
    trials: int,
    examples_dir: str | None = None,
) -> None:
    stem = _OUT_STEMS[baseline]
    out_path = _RESULTS / f"{stem}.jsonl"
    _RESULTS.mkdir(exist_ok=True)

    existing_records = _load_resume_records(out_path, baseline)
    start_trial = len(existing_records)
    if start_trial >= trials:
        print(f"[{baseline}] already have {start_trial} trials — nothing to do.")
        return
    if start_trial > 0:
        print(f"[{baseline}] resuming from trial {start_trial} "
              f"({trials - start_trial} remaining)")

    logger = ResultLogger(str(out_path), existing_records=existing_records)

    examples_block = ""
    if baseline == "B2":
        if not examples_dir:
            raise ValueError("--examples required for B2")
        examples_block = examples_as_block(examples_dir)

    for i in range(start_trial, trials):
        t0_trial = time.time()
        catalog = load_catalog(baseline)
        print(f"[{baseline}] trial {i+1}/{trials}  "
              f"(history: {len(catalog)} entries) ...", end=" ", flush=True)

        # Build prompts with current history
        if baseline == "B1":
            plan_prompt_text = b1_plan_prompt_v2(catalog)
        else:
            plan_prompt_text = b2_plan_prompt_v2(examples_block, catalog)

        # Phase 1: planning
        t0_plan = time.time()
        raw_plan, plan_usage = _llm_with_retry(
            plan_prompt_text, system=PLAN_SYSTEM_PROMPT,
            model=MODEL, reasoning_effort=REASONING_EFFORT, label="plan",
        )
        t_plan = time.time() - t0_plan
        print(f"plan({t_plan:.1f}s),", end=" ", flush=True)

        # Phase 2: coding
        code_prompt = coding_prompt(raw_plan)
        t0_code = time.time()
        raw_code, code_usage = _llm_with_retry(
            code_prompt, system=SYSTEM_PROMPT,
            model=MODEL, reasoning_effort=REASONING_EFFORT, label="code",
        )
        t_code = time.time() - t0_code

        code = extract_code(raw_code)
        t0_test = time.time()
        result = run_generated_test(code)
        t_test = time.time() - t0_test
        t_trial = time.time() - t0_trial

        status = "OK" if result["runtime_ok"] else result["failure_type"]
        tok = {k: plan_usage.get(k, 0) + code_usage.get(k, 0)
               for k in ("input_tokens", "output_tokens", "reasoning_tokens")}
        print(f"{status}  [{t_trial:.1f}s | "
              f"in={tok['input_tokens']} out={tok['output_tokens']} "
              f"reason={tok['reasoning_tokens']}]")

        record = make_record(
            baseline, i,
            prompt=code_prompt,
            system_prompt=SYSTEM_PROMPT,
            raw_response=raw_code,
            run_result=result,
            plan_prompt=plan_prompt_text,
            plan_system_prompt=PLAN_SYSTEM_PROMPT,
            plan_response=raw_plan,
            model=MODEL,
            reasoning_effort=REASONING_EFFORT,
            extra={
                "llm_calls": [
                    {"phase": "plan", "model": MODEL,
                     "reasoning_effort": REASONING_EFFORT,
                     "usage": plan_usage, "time_s": round(t_plan, 2)},
                    {"phase": "code", "model": MODEL,
                     "reasoning_effort": REASONING_EFFORT,
                     "usage": code_usage, "time_s": round(t_code, 2)},
                ],
                "usage_plan":  plan_usage,
                "usage_code":  code_usage,
                "usage_total": {
                    k: plan_usage.get(k, 0) + code_usage.get(k, 0)
                    for k in ("input_tokens", "output_tokens", "reasoning_tokens")
                },
                "time_plan_s":  round(t_plan, 2),
                "time_code_s":  round(t_code, 2),
                "time_test_s":  round(t_test, 2),
                "time_trial_s": round(t_trial, 2),
            },
        )
        logger.log(record)

        # Update catalog with this trial's property (regardless of pass/fail)
        name      = _extract_plan_field(raw_plan, "Property Name") or f"trial_{i}"
        statement = _extract_plan_field(raw_plan, "Property Statement") or "(no statement)"
        append_catalog(baseline, {
            "trial_id": i,
            "name": name,
            "statement": statement,
        })

    summary = logger.summary()
    print(f"\n=== {baseline} v2 summary ===")
    for k, v in summary.items():
        print(f"  {k}: {v}")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", required=True, choices=["B1", "B2"])
    ap.add_argument("--trials", type=int, default=100)
    ap.add_argument("--examples", default=None,
                    help="Examples directory (required for B2)")
    args = ap.parse_args()

    run_baseline_v2(
        baseline=args.baseline,
        trials=args.trials,
        examples_dir=args.examples,
    )


if __name__ == "__main__":
    main()
