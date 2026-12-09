"""Structured JSON logging for generated test results."""

import json
import time
from pathlib import Path
from typing import Any, Optional

from runner import RunResult


def make_record(
    baseline: str,          # "B1" | "B2" | "B3"
    trial_id: int,
    prompt: str,
    system_prompt: str,
    raw_response: str,
    run_result: RunResult,
    extra: Optional[dict[str, Any]] = None,
    # plan-then-code fields (None when using direct mode)
    plan_prompt: Optional[str] = None,
    plan_system_prompt: Optional[str] = None,
    plan_response: Optional[str] = None,
    # LLM configuration
    model: Optional[str] = None,
    reasoning_effort: Optional[str] = None,
) -> dict[str, Any]:
    record = {
        "baseline": baseline,
        "trial_id": trial_id,
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "mode": "plan" if plan_response is not None else "direct",
        "model": model,
        "reasoning_effort": reasoning_effort,
        # planning phase (None in direct mode)
        "plan_system_prompt": plan_system_prompt,
        "plan_prompt": plan_prompt,
        "plan_response": plan_response,
        # coding phase
        "system_prompt": system_prompt,
        "prompt": prompt,
        "raw_response": raw_response,
        **run_result,
        # annotation placeholders — filled in later
        "coverage_note": None,
        "validity": None,       # valid | invalid | trivial | unclear
        "validity_issues": [],  # e.g. ["nonexistent_api", "trivial_property"]
        "taxonomy": None,       # equivalence | decomposition | materialization | ...
    }
    if extra:
        record.update(extra)
    return record


class ResultLogger:
    def __init__(self, out_path: str | Path, existing_records: Optional[list[dict]] = None):
        self.out_path = Path(out_path)
        self.out_path.parent.mkdir(parents=True, exist_ok=True)
        # Per-trial directory sits next to the JSONL file: results/b1/
        self.trial_dir = self.out_path.parent / self.out_path.stem
        self._records: list[dict] = list(existing_records or [])

    def log(self, record: dict[str, Any]) -> None:
        self._records.append(record)

        # 1. Append to JSONL
        with self.out_path.open("a") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")

        # 2. Write per-trial directory
        t = record["trial_id"]
        tdir = self.trial_dir / f"trial_{t:03d}"
        tdir.mkdir(parents=True, exist_ok=True)

        # Planning phase artifacts (only present in plan mode)
        if record.get("plan_response") is not None:
            (tdir / "plan_system_prompt.txt").write_text(record.get("plan_system_prompt", ""))
            (tdir / "plan_prompt.txt").write_text(record.get("plan_prompt", ""))
            (tdir / "plan_response.txt").write_text(record.get("plan_response", ""))

        # Coding phase artifacts
        (tdir / "system_prompt.txt").write_text(record.get("system_prompt", ""))
        (tdir / "prompt.txt").write_text(record.get("prompt", ""))
        (tdir / "response.txt").write_text(record.get("raw_response", ""))
        (tdir / "code.py").write_text(record.get("code", ""))

        skip = {
            "system_prompt", "prompt", "raw_response", "code",
            "plan_system_prompt", "plan_prompt", "plan_response",
        }
        meta = {k: v for k, v in record.items() if k not in skip}
        (tdir / "result.json").write_text(
            json.dumps(meta, indent=2, ensure_ascii=False)
        )

    def summary(self) -> dict[str, Any]:
        total = len(self._records)
        if total == 0:
            return {"total": 0}

        def _sum_token(key: str) -> int:
            return sum(
                (r.get("usage_total") or {}).get(key, 0)
                for r in self._records
            )

        times = [r.get("time_trial_s") or 0.0 for r in self._records]
        t_total = sum(times)

        def _phase_time(key: str) -> dict[str, float]:
            phase_times = [
                r[key]
                for r in self._records
                if isinstance(r.get(key), (int, float))
            ]
            total_phase = sum(phase_times)
            return {
                "total": round(total_phase, 1),
                "avg": round(total_phase / len(phase_times), 1) if phase_times else 0.0,
            }

        return {
            "total": total,
            "syntax_ok": sum(r["syntax_ok"] for r in self._records),
            "import_ok": sum(r["import_ok"] for r in self._records),
            "runtime_ok": sum(r["runtime_ok"] for r in self._records),
            "failure_breakdown": {
                "syntax": sum(r["failure_type"] == "syntax" for r in self._records),
                "import": sum(r["failure_type"] == "import" for r in self._records),
                "runtime": sum(r["failure_type"] == "runtime" for r in self._records),
            },
            "tokens_total": {
                "input":     _sum_token("input_tokens"),
                "output":    _sum_token("output_tokens"),
                "reasoning": _sum_token("reasoning_tokens"),
            },
            "time_s": {
                "total":   round(t_total, 1),
                "avg":     round(t_total / total, 1) if total else 0.0,
                "min":     round(min(times), 1) if times else 0.0,
                "max":     round(max(times), 1) if times else 0.0,
                "llm":     _phase_time("time_llm_s"),
                "plan":    _phase_time("time_plan_s"),
                "code":    _phase_time("time_code_s"),
                "test":    _phase_time("time_test_s"),
            },
        }
