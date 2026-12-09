"""PS2 (UDF Rewrite) saturation loop.

Usage:
    python run_loop.py                   # start / resume, up to 100 rounds
    python run_loop.py --rounds 20
    python run_loop.py --resume
    python run_loop.py --resume-from 5
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

# make _shared importable
sys.path.insert(0, str(Path(__file__).parent.parent))

from PS2.agent import run_round, DEFAULT_N_TESTS, CONDA_ENV, DEFAULT_MODEL
from _shared.catalog import (
    load_catalog, append_to_catalog, catalog_names,
    load_lessons, append_lesson,
    format_lessons_for_prompt,
)
from _shared.logger import RoundLogger

PS2_DIR  = Path(__file__).parent
MAX_ROUNDS = 100


def _completed_rounds(ps2_dir: Path) -> list[int]:
    gen = ps2_dir / "generated"
    if not gen.exists():
        return []
    completed = []
    for d in sorted(gen.glob("round_*")):
        metrics = d / "metrics.json"
        if metrics.exists():
            try:
                completed.append(int(d.name.split("_")[1]))
            except ValueError:
                pass
    return completed


def run_loop(
    start_round: int,
    max_rounds: int,
    n_tests: int,
    seed: int,
    conda_env: str,
    model: str,
) -> None:
    logger = RoundLogger(PS2_DIR)
    totals = {"accepted": 0, "rejected_failing": 0, "rejected_duplicate": 0, "error": 0}

    for round_num in range(start_round, start_round + max_rounds):
        catalog     = load_catalog(PS2_DIR)
        lessons     = load_lessons(PS2_DIR)
        known_names = catalog_names(PS2_DIR)

        print(f"\n{'='*60}")
        print(f"[ps2 loop] Round {round_num:03d}  "
              f"(catalog: {len(catalog)}, lessons: {len(lessons)})")

        try:
            result = run_round(
                round_num=round_num,
                catalog=catalog,
                lessons_text=format_lessons_for_prompt(lessons, "UDFRewrite"),
                n_tests=n_tests,
                seed=seed,
                conda_env=conda_env,
                model=model,
            )
        except KeyboardInterrupt:
            print("\n[ps2 loop] Interrupted.")
            break
        except Exception as exc:
            print(f"[ps2 loop] Round {round_num} exception: {exc}")
            totals["error"] += 1
            continue

        name = result.spec_json.get("name", "")

        # Orchestrator duplicate check
        if name and name in known_names:
            result.status = "rejected_duplicate"
            result.catalog_entry["status"] = "rejected_duplicate"

        # Always record in catalog (all statuses)
        if result.catalog_entry:
            append_to_catalog(PS2_DIR, result.catalog_entry)

        # Record lesson on failure
        if result.status == "rejected_failing" and result.analysis_text:
            append_lesson(PS2_DIR, {
                "round": round_num,
                "name": name,
                "scope": "expr_specific",
                "failure_summary": result.analysis_text,
            })

        # Log round
        logger.write_round(
            round_num=round_num, ps="ps2", status=result.status,
            spec_text=result.spec_text, class_code=result.class_code,
            batch_code=result.batch_code, analysis_text=result.analysis_text,
            catalog_entry=result.catalog_entry,
            spec_usage=result.spec_usage, spec_s=result.spec_s,
            code_usage=result.code_usage, code_s=result.code_s,
            exec_s=result.exec_s,
            analyze_usage=result.analyze_usage, analyze_s=result.analyze_s,
            total_s=result.total_s, coverage=result.coverage,
        )

        totals[result.status] = totals.get(result.status, 0) + 1

        print(f"[ps2 loop] Round {round_num:03d}: {result.status} "
              f"({result.total_s:.1f}s  "
              f"spec={result.spec_usage['in']+result.spec_usage['out']} "
              f"code={result.code_usage['in']+result.code_usage['out']} tok)")
        print(f"[ps2 loop] Totals: {totals}")

    print("\n" + "=" * 60)
    print("PS2 LOOP COMPLETE")
    for k, v in totals.items():
        print(f"  {k:<25}: {v}")
    print(f"  Final catalog size     : {len(load_catalog(PS2_DIR))}")
    summary = logger.summary()
    print(f"  Total tokens in/out    : {summary.get('total_in',0)} / {summary.get('total_out',0)}")
    print("=" * 60)


def main() -> None:
    parser = argparse.ArgumentParser(description="PS2 UDFRewrite saturation loop.")
    parser.add_argument("--rounds",    type=int, default=MAX_ROUNDS)
    parser.add_argument("--resume",    action="store_true")
    parser.add_argument("--resume-from", type=int, default=None, dest="resume_from")
    parser.add_argument("--n-tests",   type=int, default=DEFAULT_N_TESTS)
    parser.add_argument("--seed",      type=int, default=0)
    parser.add_argument("--conda-env", default=CONDA_ENV)
    parser.add_argument("--model",     default=DEFAULT_MODEL)
    args = parser.parse_args()

    (PS2_DIR / "generated").mkdir(exist_ok=True)

    completed = _completed_rounds(PS2_DIR)
    if args.resume_from is not None:
        start = args.resume_from
    elif completed:
        start = max(completed) + 1
        print(f"[ps2 loop] Resuming from round {start} ({len(completed)} completed).")
    else:
        start = 1

    run_loop(
        start_round=start,
        max_rounds=args.rounds,
        n_tests=args.n_tests,
        seed=args.seed,
        conda_env=args.conda_env,
        model=args.model,
    )


if __name__ == "__main__":
    main()
