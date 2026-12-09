"""Shared CLI driver for the per-mode runners under
`proof_pipeline/proof_agent/{aggdecomp,udf,...}/{baseline,guide,template_bundle}/__main__.py`.

Each per-mode `__main__.py` is a thin wrapper that picks a mode name +
a `forbidden_substrings` scope and delegates to `run_mode_cli` here,
passing in the MP-specific *module* (catalog loader + trial-CLI hooks
+ task-prompt builder). Everything else — argparse, per-trial `run_dir`
allocation, config plumbing, batch-level summary aggregation — is
identical across MPs and lives here exactly once.

A `mp_module` is any module exposing the following attributes:

  - `MP_LABEL: str`                     — e.g. "aggdecomp", "udf"
  - `DEFAULT_CATALOG_DIR: Path`         — catalog dir default for --catalog
  - `load_trials(catalog_dir) -> list[dict]`
                                         — bulk catalog reader (used by --all)
  - `trial_stem(trial) -> str`          — canonical filename stem
  - `add_trial_cli_arg(group)`          — register the MP-specific
                                          single-trial flag (e.g. --triplet
                                          for aggdecomp, --pair for udf) into the
                                          (already mutually exclusive)
                                          argparse group
  - `parse_trial_cli_arg(args) -> dict` — convert the parsed single-trial
                                          flag value to a trial dict;
                                          called only when `--all` is False
  - `task_prompt(trial, mode, catalog_dir) -> str`
                                         — MP-specific user prompt builder
"""

from __future__ import annotations

import argparse
import asyncio
import json
from dataclasses import replace
from datetime import datetime
from pathlib import Path
from typing import Any

from .scopes import groupby_lemmas_block
from .system_prompt import SYSTEM_PROMPT
from proof_pipeline.proof_agent.lean_mcp_agent import RunConfig, run_agent


def _parse_args(mp_module: Any, mode: str) -> argparse.Namespace:
    mp_label = mp_module.MP_LABEL
    parser = argparse.ArgumentParser(
        prog=f"python -m proof_pipeline.proof_agent.{mp_label}.{mode}",
        description=(
            f"{mp_label.upper()} {mode} MCP arm — run the MCP-based agent "
            f"on every trial in a catalog (or one named trial) and aggregate "
            f"per-trial results.\n\n"
            f"The agent's per-trial inner loop is `lean_mcp_agent.run_agent` "
            f"— this runner only handles catalog parsing, per-trial `run_dir`"
            f" allocation, config plumbing, and batch-level summary "
            f"aggregation."
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--catalog",
        type=Path,
        default=mp_module.DEFAULT_CATALOG_DIR,
        help=f"catalog directory (default: {mp_module.DEFAULT_CATALOG_DIR})",
    )
    source = parser.add_mutually_exclusive_group(required=True)
    mp_module.add_trial_cli_arg(source)
    source.add_argument(
        "--all",
        action="store_true",
        help="batch mode: run every trial from --catalog",
    )
    parser.add_argument(
        "--model",
        default="gpt-5.5",
        help="OpenAI model (default: gpt-5.5)",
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
        help="max agent turns per trial (default: 24)",
    )
    parser.add_argument(
        "--max-tokens",
        type=int,
        default=65536,
        help="max output tokens per LLM call",
    )
    parser.add_argument(
        "--tool-output-cap",
        type=int,
        default=16000,
        help="max chars of any single tool result fed back to the LLM",
    )
    parser.add_argument(
        "--max-trials",
        type=int,
        default=None,
        help="(debug) cap on number of trials to dispatch in --all mode",
    )
    parser.add_argument(
        "--concurrency",
        type=int,
        default=4,
        help=(
            "max trials run in parallel (default: 4). Each trial spawns "
            "its own MCP server + Lean process, so keep this modest. "
            "Ignored under --step (which is single-trial and interactive)."
        ),
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help="run output dir (default: result/run-<ts>)",
    )
    parser.add_argument(
        "--step",
        action="store_true",
        help="step mode (interactive turn-by-turn); only with a single trial",
    )
    parser.add_argument(
        "--show-reasoning",
        action="store_true",
        help="capture the model's reasoning summary (extra output tokens)",
    )
    parser.add_argument(
        "--hide-groupby",
        action="store_true",
        help=(
            "ablation: hide Lemma/GroupBy.lean entirely (the file + every "
            "groupBy_* lemma name) so the agent cannot use the pre-baked "
            "per-operation decomposition lemmas and must derive decomposition "
            "itself. Appends scopes.groupby_lemmas_block() to the scope."
        ),
    )
    parser.add_argument(
        "--no-soundness-guard",
        action="store_true",
        help=(
            "drop the soundness-guard prose from the task prompt "
            "(anti-vacuity + build-from-Expr/no-udf/keep-null-convention). "
            "AggDecomp only; UDF has no such guard and ignores this flag."
        ),
    )
    args = parser.parse_args()
    if args.step and args.all:
        parser.error("--step only works with a single trial selection, not --all")
    if args.concurrency < 1:
        parser.error("--concurrency must be >= 1")
    return args


def _resolve_trials(args: argparse.Namespace, mp_module: Any) -> list[dict]:
    if args.all:
        trials = mp_module.load_trials(args.catalog)
        if args.max_trials is not None:
            trials = trials[: args.max_trials]
        return trials
    return [mp_module.parse_trial_cli_arg(args)]


def _exception_summary(error: Exception, model: str, mp_label: str, mode: str) -> dict:
    """A summary-shaped record for trials that crashed before the agent
    loop produced one — so batch aggregation never KeyErrors."""
    return {
        "task": f"{mp_label}_{mode}",
        "status": f"orchestrator_exception: {type(error).__name__}: {error}",
        "model": model,
        "turns": 0,
        "totals": {
            "input_tokens": 0,
            "cached_input_tokens": 0,
            "output_tokens": 0,
            "reasoning_tokens": 0,
            "total_tokens": 0,
            "llm_seconds": 0.0,
        },
        "cost_usd": 0.0,
        "guard_blocks": 0,
        "proof_submitted": False,
        "proof_saved": False,
    }


def run_mode_cli(
    *,
    mp_module: Any,
    mode: str,
    scope: tuple[str, ...],
    runner_dir: Path,
) -> int:
    """CLI entry point shared by every per-MP, per-mode runner.

    `mp_module` is the MP-specific module providing the catalog +
    trial-CLI + task-prompt hooks listed in this file's docstring.
    `mode` selects the per-mode addendum the MP's `task_prompt`
    chooses and labels the run in summary.json. `scope` is the
    `forbidden_substrings` tuple appropriate for the (MP, mode) pair
    (built by `proof_pipeline.proof_agent._shared.scopes`). `runner_dir` is
    the directory of the calling `__main__.py` — used to compute the
    default `<runner_dir>/result/run-<ts>/` output location."""
    mp_label = mp_module.MP_LABEL
    args = _parse_args(mp_module, mode)
    trials = _resolve_trials(args, mp_module)

    run_dir = args.output or (
        runner_dir / "result" / f"run-{datetime.now():%Y%m%d-%H%M%S}"
    )
    run_dir.mkdir(parents=True, exist_ok=True)

    effective_scope = scope + (groupby_lemmas_block() if args.hide_groupby else ())

    config = RunConfig(
        model=args.model,
        reasoning_effort=args.reasoning_effort,
        max_turns=args.max_turns,
        max_tokens=args.max_tokens,
        tool_output_cap=args.tool_output_cap,
        step=args.step,
        show_reasoning=args.show_reasoning,
        forbidden_substrings=effective_scope,
        task_label=f"{mp_label}_{mode}",
    )

    print(f"mp        : {mp_label}")
    print(f"mode      : {mode}")
    print(f"run dir   : {run_dir}")
    print(f"catalog   : {args.catalog}")
    print(f"trials    : {len(trials)}")
    print(
        f"model     : {args.model} "
        f"(effort={args.reasoning_effort}, max-turns={args.max_turns})"
    )
    print(f"scope     : {config.forbidden_substrings}")

    n = len(trials)
    parallel = args.concurrency > 1 and n > 1
    semaphore = asyncio.Semaphore(args.concurrency)
    results: list[dict | None] = [None] * n

    async def _run_one(index: int, trial: dict) -> None:
        stem = mp_module.trial_stem(trial)
        trial_dir = run_dir / "trials" / stem
        trial_dir.mkdir(parents=True, exist_ok=True)
        tag = f"{index + 1:02d}/{n}" if parallel else ""
        trial_config = replace(config, log_tag=tag)
        async with semaphore:
            print(f"\n── {f'[{tag}] ' if tag else ''}{stem} ── start", flush=True)
            try:
                summary = await run_agent(
                    task_prompt=mp_module.task_prompt(
                        trial,
                        mode=mode,
                        catalog_dir=args.catalog,
                        include_soundness_guard=not args.no_soundness_guard,
                    ),
                    system_prompt=SYSTEM_PROMPT,
                    run_dir=trial_dir,
                    config=trial_config,
                )
            except Exception as error:  # noqa: BLE001
                print(
                    f"  {f'[{tag}] ' if tag else ''}EXCEPTION "
                    f"{type(error).__name__}: {error}",
                    flush=True,
                )
                summary = _exception_summary(error, args.model, mp_label, mode)
        results[index] = {"stem": stem, **summary}

    async def _run_all() -> None:
        await asyncio.gather(*(_run_one(i, t) for i, t in enumerate(trials)))

    try:
        asyncio.run(_run_all())
    except KeyboardInterrupt:
        print("\ninterrupted — writing partial batch summary")

    per_trial: list[dict] = [r for r in results if r is not None]

    status_counts: dict[str, int] = {}
    total_cost = 0.0
    total_tokens = 0
    for summary in per_trial:
        status_counts[summary["status"]] = status_counts.get(summary["status"], 0) + 1
        if summary.get("cost_usd"):
            total_cost += summary["cost_usd"]
        total_tokens += summary.get("totals", {}).get("total_tokens", 0)

    run_config = {
        "catalog": str(args.catalog),
        "selection": "all" if args.all else "single",
        "max_trials": args.max_trials,
        "concurrency": args.concurrency,
        "model": args.model,
        "reasoning_effort": args.reasoning_effort,
        "max_turns": args.max_turns,
        "max_tokens": args.max_tokens,
        "tool_output_cap": args.tool_output_cap,
        "soundness_guard": not args.no_soundness_guard,
        "hide_groupby": args.hide_groupby,
        "forbidden_substrings": list(config.forbidden_substrings),
        "step": args.step,
        "show_reasoning": args.show_reasoning,
        "run_dir": str(run_dir),
    }
    batch_summary = {
        "mp": mp_label,
        "mode": mode,
        "config": run_config,
        "catalog": str(args.catalog),
        "model": args.model,
        "reasoning_effort": args.reasoning_effort,
        "max_turns": args.max_turns,
        "soundness_guard": not args.no_soundness_guard,
        "n_trials": len(trials),
        "n_completed": len(per_trial),
        "status_counts": status_counts,
        "total_tokens": total_tokens,
        "total_cost_usd": round(total_cost, 4),
        "trials": per_trial,
    }
    (run_dir / "summary.json").write_text(
        json.dumps(batch_summary, indent=2, ensure_ascii=False) + "\n"
    )

    print("\n=== batch summary ===")
    print(f"status counts : {status_counts}")
    print(f"total tokens  : {total_tokens}")
    print(f"total cost    : ${total_cost:.4f}")
    print(f"artifacts     : {run_dir}")
    return 0 if status_counts.get("success", 0) > 0 else 1
