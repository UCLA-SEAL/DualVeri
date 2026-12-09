"""Unified CLI for property-card generation (agentic discovery loops).

PS1 = HOERewrite
PS2 = UDFRewrite
PS3 = AggDecomp
PS5 = BagRel

Usage:
    python run.py --ps ps1 --rounds 250
    python run.py --ps ps2 --resume
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--ps",      required=True, choices=["ps1","ps2","ps3","ps5"])
    parser.add_argument("--rounds",  type=int, default=250)
    parser.add_argument("--resume",  action="store_true")
    parser.add_argument("--resume-from", type=int, default=None, dest="resume_from")
    parser.add_argument("--n-tests", type=int, default=None)
    parser.add_argument("--seed",    type=int, default=0)
    parser.add_argument("--conda-env", default=None)
    parser.add_argument("--model",   default=None)
    args = parser.parse_args()

    if args.ps == "ps1":
        from PS1.run_loop import run_loop, _completed_rounds, PS1_DIR
        from PS1.agent import DEFAULT_N_TESTS, CONDA_ENV, DEFAULT_MODEL
        ps_dir = PS1_DIR
    elif args.ps == "ps2":
        from PS2.run_loop import run_loop, _completed_rounds, PS2_DIR
        from PS2.agent import DEFAULT_N_TESTS, CONDA_ENV, DEFAULT_MODEL
        ps_dir = PS2_DIR
    elif args.ps == "ps3":
        from PS3.run_loop import run_loop, _completed_rounds, PS3_DIR
        from PS3.agent import DEFAULT_N_TESTS, CONDA_ENV, DEFAULT_MODEL
        ps_dir = PS3_DIR
    else:
        from PS5.run_loop import run_loop, _completed_rounds, PS5_DIR
        from PS5.agent import DEFAULT_N_TESTS, CONDA_ENV, DEFAULT_MODEL
        ps_dir = PS5_DIR

    (ps_dir / "generated").mkdir(exist_ok=True)
    completed = _completed_rounds(ps_dir)
    if args.resume_from is not None:
        start = args.resume_from
    elif args.resume and completed:
        start = max(completed) + 1
        print(f"[{args.ps}] Resuming from round {start} ({len(completed)} completed).")
    else:
        start = 1

    run_loop(
        start_round=start,
        max_rounds=args.rounds,
        n_tests=args.n_tests if args.n_tests is not None else DEFAULT_N_TESTS,
        seed=args.seed,
        conda_env=args.conda_env or CONDA_ENV,
        model=args.model or DEFAULT_MODEL,
    )


if __name__ == "__main__":
    main()
