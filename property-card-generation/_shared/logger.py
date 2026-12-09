"""Round-focused logger for agentic-PBT.

Per-round JSONL record with per-phase token tracking:
  spec_in, spec_out, spec_s
  code_in, code_out, code_s
  analyze_in, analyze_out, analyze_s   (failure only, else 0)
  exec_s, total_s
  total_in, total_out

Per-round folder: generated/round_NNN/
  property.md  — the proposed property card (# Name / **statement** / **notes**)
  class_code.py — the pbt-core instantiation validated by 20 PBT executions
  batch_test.py — generated workload used for validation and coverage replay
  catalog_entry.json — the proposed property's catalog metadata
  metrics.json — validation summary + per-phase tokens/timing + catalog entry
"""

import json
import time
from pathlib import Path


def strands_usage_to_dict(usage: dict) -> dict:
    """Normalise Strands agent usage dict to {in, out} keys."""
    return {
        "in":  usage.get("inputTokens", 0),
        "out": usage.get("outputTokens", 0),
    }


class RoundLogger:
    def __init__(self, ps_dir: Path):
        self.ps_dir = ps_dir
        self.generated_dir = ps_dir / "generated"
        self.generated_dir.mkdir(parents=True, exist_ok=True)
        self.jsonl_path = ps_dir / "runs.jsonl"

    def round_dir(self, round_num: int) -> Path:
        d = self.generated_dir / f"round_{round_num:03d}"
        d.mkdir(parents=True, exist_ok=True)
        return d

    def write_round(
        self,
        round_num: int,
        ps: str,
        status: str,
        spec_text: str,
        class_code: str,
        batch_code: str,
        analysis_text: str,
        catalog_entry: dict,
        # per-phase usage and timing
        spec_usage: dict,   # {in, out}
        spec_s: float,
        code_usage: dict,   # {in, out}
        code_s: float,
        exec_s: float,
        analyze_usage: dict,  # {in, out}
        analyze_s: float,
        total_s: float,
        coverage: dict | None = None,
    ) -> None:
        rdir = self.round_dir(round_num)

        # Property card is the primary artifact; class_code is the validated
        # instantiation. spec_text is already in property-card form
        # (# Name / **statement** / **notes**).
        (rdir / "property.md").write_text(spec_text)
        (rdir / "class_code.py").write_text(class_code)
        (rdir / "catalog_entry.json").write_text(json.dumps(catalog_entry, indent=2) + "\n")
        batch_path = rdir / "batch_test.py"
        if batch_code:
            batch_path.write_text(batch_code)
        else:
            batch_path.unlink(missing_ok=True)

        # Metrics record (validation summary; folds in any failure analysis)
        total_in = spec_usage["in"] + code_usage["in"] + analyze_usage["in"]
        total_out = spec_usage["out"] + code_usage["out"] + analyze_usage["out"]

        record = {
            "round": round_num,
            "ps": ps,
            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "status": status,
            # per-phase tokens
            "spec_in":      spec_usage["in"],
            "spec_out":     spec_usage["out"],
            "spec_s":       round(spec_s, 2),
            "code_in":      code_usage["in"],
            "code_out":     code_usage["out"],
            "code_s":       round(code_s, 2),
            "analyze_in":   analyze_usage["in"],
            "analyze_out":  analyze_usage["out"],
            "analyze_s":    round(analyze_s, 2),
            # execution
            "exec_s":       round(exec_s, 2),
            "total_s":      round(total_s, 2),
            # aggregated
            "total_in":     total_in,
            "total_out":    total_out,
            # coverage
            "coverage":     coverage or {},
            # failure analysis (empty for accepted rounds)
            "analysis":     analysis_text or "",
            # catalog entry for this round (name / result_kind / status ...)
            "catalog_entry": catalog_entry,
        }

        (rdir / "metrics.json").write_text(json.dumps(record, indent=2))

        # Append to JSONL
        with self.jsonl_path.open("a") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")

    def summary(self) -> dict:
        if not self.jsonl_path.exists():
            return {"total": 0}
        records = [json.loads(l) for l in self.jsonl_path.read_text().splitlines() if l]
        if not records:
            return {"total": 0}

        def _sum(key: str) -> int:
            return sum(r.get(key, 0) for r in records)

        status_counts: dict[str, int] = {}
        for r in records:
            status_counts[r.get("status", "unknown")] = \
                status_counts.get(r.get("status", "unknown"), 0) + 1

        return {
            "total": len(records),
            "by_status": status_counts,
            "total_in":  _sum("total_in"),
            "total_out": _sum("total_out"),
            "spec_in":   _sum("spec_in"),
            "spec_out":  _sum("spec_out"),
            "code_in":   _sum("code_in"),
            "code_out":  _sum("code_out"),
            "avg_spec_s":    round(sum(r.get("spec_s",0) for r in records) / len(records), 1),
            "avg_code_s":    round(sum(r.get("code_s",0) for r in records) / len(records), 1),
            "avg_exec_s":    round(sum(r.get("exec_s",0) for r in records) / len(records), 1),
            "avg_total_s":   round(sum(r.get("total_s",0) for r in records) / len(records), 1),
        }
