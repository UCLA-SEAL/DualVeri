"""PS3 (Agg Decomp) round runner.

Round flow:
  1. Spec   (LLM)        → property card (# Name / **statement** / **notes**) + spec_json
  2. Inst   (LLM)        → class_code.py  [pbt-core AggProperty / AggDecompProgram]
  3. Gen    (orchestr.)  → batch test that validates the card via PBT execution
  4. Exec   (subprocess) → TestResult
  5. Anal   (LLM, fail)  → failure analysis (folded into metrics)

Persisted per round: property.md + class_code.py + metrics.json
"""

from __future__ import annotations

import json
import re
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

from strands import Agent
from strands.models.openai import OpenAIModel

AGENT_DIR = Path(__file__).parent.resolve()
REPO_ROOT  = AGENT_DIR.parent.parent
PBTCORE   = REPO_ROOT / "pbt-core"
KEY_PATH   = REPO_ROOT / "C1" / "openai.key"

DEFAULT_MODEL   = "gpt-5.5"
DEFAULT_N_TESTS = 15
CONDA_ENV       = "pyspark-4.1.1"


# ---------------------------------------------------------------------------
# Dataclasses
# ---------------------------------------------------------------------------

@dataclass
class RoundResult:
    round_num: int
    status: str  # accepted | rejected_failing | syntax_error | runtime_error | rejected_duplicate
    spec_text: str
    spec_json: dict
    class_code: str
    batch_code: str
    analysis_text: str
    catalog_entry: dict
    spec_usage:     dict = field(default_factory=lambda: {"in": 0, "out": 0})
    spec_s:         float = 0.0
    code_usage:     dict = field(default_factory=lambda: {"in": 0, "out": 0})
    code_s:         float = 0.0
    exec_s:         float = 0.0
    analyze_usage:  dict = field(default_factory=lambda: {"in": 0, "out": 0})
    analyze_s:      float = 0.0
    total_s:        float = 0.0
    coverage:       dict = field(default_factory=dict)


# ---------------------------------------------------------------------------
# Agent factory
# ---------------------------------------------------------------------------

_MIN_MODEL = "gpt-5.5"

def _check_model(model: str) -> None:
    """Reject models below gpt-5.5 to prevent accidental use of weaker models."""
    import re
    m = re.search(r"(\d+)(?:\.(\d+))?", model)
    if not m:
        raise ValueError(f"Cannot parse model version from '{model}'; must be >= {_MIN_MODEL}")
    major, minor = int(m.group(1)), int(m.group(2) or 0)
    if (major, minor) < (5, 5):
        raise ValueError(
            f"Model '{model}' is below the minimum allowed ({_MIN_MODEL}). "
            f"Set DEFAULT_MODEL or pass --model explicitly."
        )


def make_agent(model: str = DEFAULT_MODEL) -> Agent:
    _check_model(model)
    import os
    key = os.environ.get("OPENAI_API_KEY")
    if not key and KEY_PATH.exists():
        key = KEY_PATH.read_text().strip()
    if not key:
        raise RuntimeError(f"No OpenAI key found (checked env and {KEY_PATH})")
    return Agent(
        model=OpenAIModel(model_id=model, client_args={"api_key": key},
                          params={"reasoning_effort": "medium"}),
        system_prompt=(
            "You are a research engineer specialising in PySpark aggregation semantics "
            "and property-based testing. Follow instructions precisely."
        ),
    )


# ---------------------------------------------------------------------------
# Agent call helper
# ---------------------------------------------------------------------------

def _agent_call(agent: Agent, prompt: str) -> tuple[str, dict, float]:
    metrics = agent.event_loop_metrics
    inv_before = len(metrics.agent_invocations)
    t0 = time.time()
    result = agent(prompt)
    elapsed = time.time() - t0
    raw = str(result)

    new_invs = metrics.agent_invocations[inv_before:]
    in_tok, out_tok = 0, 0
    for inv in new_invs:
        u = inv.usage
        if isinstance(u, dict):
            in_tok  += u.get('inputTokens', 0)
            out_tok += u.get('outputTokens', 0)
        else:
            in_tok  += getattr(u, 'inputTokens', 0) or 0
            out_tok += getattr(u, 'outputTokens', 0) or 0

    return raw, {"in": in_tok, "out": out_tok}, elapsed


# ---------------------------------------------------------------------------
# Extraction helpers
# ---------------------------------------------------------------------------

def _extract_json(text: str) -> dict:
    m = re.search(r"```json\s*(\{.*?\})\s*```", text, re.DOTALL)
    if not m:
        raise ValueError("No ```json ... ``` block found.")
    return json.loads(m.group(1))


def _extract_python(text: str) -> str:
    m = re.search(r"```python\s*(.*?)\s*```", text, re.DOTALL)
    if not m:
        raise ValueError("No ```python ... ``` block found.")
    return m.group(1)


def _class_name(code: str, fallback: str) -> str:
    m = re.search(r"^class\s+(\w+)", code, re.MULTILINE)
    return m.group(1) if m else fallback


# ---------------------------------------------------------------------------
# Batch test generation via pbt-core
# ---------------------------------------------------------------------------

def _generate_batch_test(class_code: str, class_name: str, n_tests: int, seed: int) -> str:
    """Generate batch test using module-level try/except blocks.

    AggDecompProgram generates standalone scripts with module-level `import *`
    which cannot be placed inside function bodies. Each test runs as a separate
    top-level try/except block so `import *` remains at module level.
    """
    import random
    if str(PBTCORE) not in sys.path:
        sys.path.insert(0, str(PBTCORE))

    from abc import ABC, abstractmethod
    from typing import List, Optional
    from pbt.Spark.AggDecomp.AggDecompProgram import AggProperty, AggDecompProgram
    from generator.util import sample_int
    from error.Error import GenerationError

    ns = {
        "ABC": ABC, "abstractmethod": abstractmethod,
        "List": List, "Optional": Optional,
        "AggProperty": AggProperty,
        "sample_int": sample_int,
    }
    exec(compile(class_code, "<generated>", "exec"), ns)
    new_cls = ns[class_name]

    random.seed(seed)
    test_codes: list[str] = []
    attempts = 0
    while len(test_codes) < n_tests and attempts < 100 * n_tests:
        attempts += 1
        try:
            code = AggDecompProgram().get_test(prop_class=new_cls)
            compile(code, "<generated>", "exec")  # reject if syntax error
            test_codes.append(code)
        except (GenerationError, SyntaxError, Exception):
            continue

    if len(test_codes) < n_tests:
        raise RuntimeError(f"Only generated {len(test_codes)}/{n_tests} tests after {attempts} attempts.")

    def _indent(text: str, spaces: int = 4) -> str:
        pad = " " * spaces
        return "\n".join(pad + line if line.strip() else "" for line in text.splitlines())

    lines = [
        f"# Batch test — {class_name} — {n_tests} tests",
        "# Generated by agentic-PBT PS4/agent.py",
        "",
        "import sys as _sys, traceback as _tb, json as _json, os as _os",
        f"_sys.path.insert(0, {str(PBTCORE)!r})",
        "",
        "_RESULTS = []",
        "",
    ]

    for i, code in enumerate(test_codes):
        lines.append(f"# ── test_{i} ──")
        lines.append("try:")
        lines.append(_indent(code))
        lines.append(f'    _RESULTS.append(("PASS", {i}, ""))')
        lines.append(f'    print("[test_{i}] PASS")')
        lines.append("except Exception as _e:")
        lines.append(f'    _RESULTS.append(("FAIL", {i}, _tb.format_exc()))')
        lines.append(f'    print("[test_{i}] FAIL")')
        lines.append("    print(_tb.format_exc())")
        lines.append("")

    lines += [
        '_n_pass = sum(1 for r in _RESULTS if r[0] == "PASS")',
        f'print(f"\\nRESULTS: {{_n_pass}}/{n_tests} passed")',
        "",
        '_out = _os.environ.get("_BATCH_RESULTS_JSON", "")',
        "if _out:",
        "    _json.dump(",
        '        [{"index": i, "status": s, "traceback": tb} for s, i, tb in _RESULTS],',
        "        open(_out, 'w'),",
        "    )",
        "",
        f"_sys.exit(0 if _n_pass == {n_tests} else 1)",
    ]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Round runner
# ---------------------------------------------------------------------------

def run_round(
    round_num: int,
    catalog: list[dict],
    lessons_text: str,
    n_tests: int = DEFAULT_N_TESTS,
    seed: int = 0,
    conda_env: str = CONDA_ENV,
    model: str = DEFAULT_MODEL,
) -> RoundResult:
    from PS4.prompt import build_spec_prompt, build_instantiate_prompt, build_failure_analysis_prompt
    from _shared.runner import run_batch_test, compute_coverage
    import time

    t_start = time.time()
    agent = make_agent(model)

    # ── Phase 1: Spec ──────────────────────────────────────────────────────
    spec_prompt = build_spec_prompt(catalog, lessons_text)
    spec_raw, spec_usage, spec_s = _agent_call(agent, spec_prompt)
    print(f"\n[ps4 r{round_num:03d}] spec done ({spec_s:.1f}s)")

    try:
        spec_json = _extract_json(spec_raw)
    except Exception as exc:
        return RoundResult(
            round_num=round_num, status="spec_error",
            spec_text=spec_raw, spec_json={}, class_code="", batch_code="",
            analysis_text=str(exc), catalog_entry={},
            spec_usage=spec_usage, spec_s=spec_s,
            total_s=time.time() - t_start,
        )

    name = spec_json.get("name", f"Unknown_{round_num:03d}")
    m = re.search(r"```json", spec_raw)
    spec_plan = spec_raw[:m.start()].strip() if m else spec_raw

    # ── Phase 2: Instantiate ───────────────────────────────────────────────
    inst_prompt = build_instantiate_prompt(spec_json)
    code_raw, code_usage, code_s = _agent_call(agent, inst_prompt)
    print(f"[ps4 r{round_num:03d}] instantiate done ({code_s:.1f}s)")

    try:
        class_code = _extract_python(code_raw)
        compile(class_code, "<ps4-inst>", "exec")
    except SyntaxError as exc:
        retry_prompt = (
            f"Syntax error in your output: {exc}\n"
            "Output a corrected ```python ... ``` block only."
        )
        code_raw2, code_usage2, code_s2 = _agent_call(agent, retry_prompt)
        code_usage = {"in": code_usage["in"] + code_usage2["in"],
                      "out": code_usage["out"] + code_usage2["out"]}
        code_s += code_s2
        try:
            class_code = _extract_python(code_raw2)
            compile(class_code, "<ps4-inst-retry>", "exec")
        except (SyntaxError, ValueError):
            return _make_failed_result(
                round_num, "syntax_error", spec_plan, spec_json,
                str(class_code if 'class_code' in dir() else ""),
                spec_usage, spec_s, code_usage, code_s, time.time() - t_start,
            )
    except ValueError:
        return _make_failed_result(
            round_num, "syntax_error", spec_plan, spec_json, "",
            spec_usage, spec_s, code_usage, code_s, time.time() - t_start,
        )

    class_name = _class_name(class_code, name)

    # ── Phase 3: Generate batch test ───────────────────────────────────────
    try:
        batch_code = _generate_batch_test(class_code, class_name, n_tests, seed + round_num)
    except Exception as exc:
        return _make_failed_result(
            round_num, "runtime_error", spec_plan, spec_json, class_code,
            spec_usage, spec_s, code_usage, code_s, time.time() - t_start,
            analysis=f"Batch test generation failed: {exc}",
        )

    # ── Phase 4: Execute ───────────────────────────────────────────────────
    test_result = run_batch_test(batch_code, conda_env, timeout_s=300)
    exec_s = test_result.elapsed_s
    print(f"[ps4 r{round_num:03d}] exec done ({exec_s:.1f}s): "
          f"{test_result.n_pass}/{test_result.n_tests} passed")

    coverage = compute_coverage(batch_code, spec_json.get("val_types", []))

    if test_result.all_passed:
        status = "accepted"
        analysis_text = ""
        analyze_usage = {"in": 0, "out": 0}
        analyze_s = 0.0
    else:
        # ── Phase 5: Analyze ───────────────────────────────────────────────
        fail_prompt = build_failure_analysis_prompt(class_code, test_result.failures)
        anal_raw, analyze_usage, analyze_s = _agent_call(agent, fail_prompt)
        print(f"[ps4 r{round_num:03d}] analyze done ({analyze_s:.1f}s)")

        try:
            anal_json = _extract_json(anal_raw)
            analysis_text = anal_json.get("failure_summary", anal_raw)
        except Exception:
            analysis_text = anal_raw

        status = "rejected_failing"

    total_s = time.time() - t_start

    catalog_entry = {
        "name":       name,
        "aggregator": spec_json.get("aggregator", ""),
        "recombine":  spec_json.get("recombine", ""),
        "relation":   spec_json.get("relation", "equal"),
        "key_types":  spec_json.get("key_types", ["int", "bool", "string"]),
        "val_types":  spec_json.get("val_types", ["int"]),
        "epsilon_abs": spec_json.get("epsilon_abs", 1e-6),
        "epsilon_rel": spec_json.get("epsilon_rel", 1e-6),
        "rationale":  spec_json.get("rationale", ""),
        "status":     status,
        "round":      round_num,
    }

    return RoundResult(
        round_num=round_num, status=status,
        spec_text=spec_plan, spec_json=spec_json,
        class_code=class_code, batch_code=batch_code,
        analysis_text=analysis_text, catalog_entry=catalog_entry,
        spec_usage=spec_usage, spec_s=spec_s,
        code_usage=code_usage, code_s=code_s,
        exec_s=exec_s,
        analyze_usage=analyze_usage, analyze_s=analyze_s,
        total_s=total_s, coverage=coverage,
    )


def _make_failed_result(
    round_num, status, spec_plan, spec_json, class_code,
    spec_usage, spec_s, code_usage, code_s, total_s,
    analysis="",
) -> RoundResult:
    name = spec_json.get("name", f"Unknown_{round_num:03d}")
    return RoundResult(
        round_num=round_num, status=status,
        spec_text=spec_plan, spec_json=spec_json,
        class_code=class_code, batch_code="",
        analysis_text=analysis,
        catalog_entry={
            "name":       name,
            "aggregator": spec_json.get("aggregator", ""),
            "recombine":  spec_json.get("recombine", ""),
            "relation":   spec_json.get("relation", "equal"),
            "val_types":  spec_json.get("val_types", ["int"]),
            "rationale":  spec_json.get("rationale", ""),
            "status": status, "round": round_num,
        },
        spec_usage=spec_usage, spec_s=spec_s,
        code_usage=code_usage, code_s=code_s,
        total_s=total_s,
    )
