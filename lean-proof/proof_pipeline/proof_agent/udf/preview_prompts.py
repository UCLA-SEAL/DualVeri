"""Dump the exact (system_prompt, task_prompt) pair the UDF proof_agent
runners would feed the LLM for a given (pair, mode).

The runner sends `system_prompt` as the OpenAI Responses `instructions=`
and `task_prompt` as the first user message — they are two slots, not
one concatenated blob, but for inspection we render them back-to-back
with a divider so you can sanity-check both before launching a run.

Examples (from repo root):

    # baseline prompt for the first pair in the default catalog
    python -m proof_pipeline.proof_agent.udf.preview_prompts

    # one named pair, all three modes side by side
    python -m proof_pipeline.proof_agent.udf.preview_prompts \\
        --pair double_is_na_n --mode all

    # write each (pair, mode) pair to a separate file under
    # udf/result/preview-prompts/
    python -m proof_pipeline.proof_agent.udf.preview_prompts \\
        --all --mode all --output-dir
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from proof_pipeline.proof_agent._shared.system_prompt import SYSTEM_PROMPT
from proof_pipeline.proof_agent.udf._shared.catalog import (
    DEFAULT_CATALOG_DIR,
    load_trials,
    trial_stem,
)
from proof_pipeline.proof_agent.udf._shared.prompts import task_prompt

_MODES = ("baseline", "guide", "template_bundle")
_DEFAULT_OUTPUT_DIR = Path(__file__).resolve().parent / "result" / "preview-prompts"


def _parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--catalog",
        type=Path,
        default=DEFAULT_CATALOG_DIR,
        help=f"catalog directory (default: {DEFAULT_CATALOG_DIR})",
    )
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--pair",
        help="single pair name (default: first pair in catalog)",
    )
    source.add_argument(
        "--all",
        action="store_true",
        help="every pair in --catalog (single-arg only)",
    )
    parser.add_argument(
        "--mode",
        default="baseline",
        choices=(*_MODES, "all"),
        help="which mode's task prompt to render (default: baseline)",
    )
    parser.add_argument(
        "--output-dir",
        nargs="?",
        const=_DEFAULT_OUTPUT_DIR,
        type=Path,
        default=None,
        help=(
            "write one file per (pair, mode) under this dir "
            f"(default if flag passed bare: {_DEFAULT_OUTPUT_DIR})"
        ),
    )
    return parser.parse_args()


def _resolve_pairs(args: argparse.Namespace) -> list[dict]:
    catalog_pairs = load_trials(args.catalog)
    if args.all:
        return catalog_pairs
    if args.pair:
        path = Path(args.catalog) / "pairs_lean.json"
        all_pairs = json.loads(path.read_text()).get("pairs", [])
        for pair in all_pairs:
            if pair["name"] == args.pair:
                return [pair]
        raise SystemExit(
            f"pair {args.pair!r} not found in {path} "
            f"(catalog has {len(all_pairs)} pairs)"
        )
    return catalog_pairs[:1]


def _resolve_modes(args: argparse.Namespace) -> tuple[str, ...]:
    return _MODES if args.mode == "all" else (args.mode,)


def _render(pair: dict, mode: str, catalog_dir: Path) -> str:
    body = task_prompt(pair, mode=mode, catalog_dir=catalog_dir)
    return (
        f"# === system_prompt (instructions=) ===\n\n"
        f"{SYSTEM_PROMPT.rstrip()}\n\n"
        f"# === task_prompt (first user message) ===\n\n"
        f"{body.rstrip()}\n"
    )


def main() -> int:
    args = _parse_args()
    pairs = _resolve_pairs(args)
    modes = _resolve_modes(args)

    if args.output_dir is None:
        for idx, pair in enumerate(pairs):
            for jdx, mode in enumerate(modes):
                if idx > 0 or jdx > 0:
                    print("\n" + "=" * 72 + "\n")
                print(f"## pair={trial_stem(pair)}  mode={mode}\n")
                print(_render(pair, mode, args.catalog))
        return 0

    args.output_dir.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []
    for pair in pairs:
        stem = trial_stem(pair)
        for mode in modes:
            out_path = args.output_dir / f"{stem}__{mode}.md"
            out_path.write_text(_render(pair, mode, args.catalog))
            written.append(out_path)
    print(f"wrote {len(written)} prompt file(s) under {args.output_dir}")
    for p in written[:8]:
        print(f"  {p.name}")
    if len(written) > 8:
        print(f"  ... and {len(written) - 8} more")
    return 0


if __name__ == "__main__":
    sys.exit(main())
