"""UDF trial catalog loading + library lookup + CLI hooks.

This module is the UDF half of the `mp_module` protocol consumed by
`proof_pipeline.proof_agent._shared.runner.run_mode_cli` — see that file's
docstring for the full attribute list. Concretely, this module exposes
the catalog reader (`load_trials`), the canonical filename stem
(`trial_stem`), and the MP-specific single-trial CLI parser
(`add_trial_cli_arg` / `parse_trial_cli_arg`) for the runner.

For UDF a "trial" is the `(udf, builtin)` *pair* the on-disk catalog
ships under `pairs_lean.json`, so `parse_trial_cli_arg` interprets the
runner's `--pair <name>` flag as one such pair (resolved against the
catalog file).

Arity scope — 1- to 4-column pairs. `PropertySkeleton/Raw/UDF.lean` (and
`Bundle/UDF.lean`) ship single-, binary-, ternary-, and quaternary-column
UDF skeletons (a multi-column pair reads its named columns into a product
carrier `Expr (T1 × … ) Out`), so `load_trials` keeps pairs with one to
four input columns. Only pairs reading more than four columns have no
N-ary skeleton and are dropped; the in/out decision among the kept pairs
is delegated to the agentic scope pre-step (`scope_verdicts.json`).
"""

from __future__ import annotations

import argparse
import json
from functools import lru_cache
from pathlib import Path

MP_LABEL = "udf"

_REPO_ROOT = Path(__file__).resolve().parents[4]

DEFAULT_CATALOG_DIR = (
    _REPO_ROOT / "proof_pipeline" / "candidate_generation" / "udf" / "catalog"
)


@lru_cache(maxsize=None)
def _load_lib(catalog_dir: Path, name: str) -> dict[str, dict]:
    """Load `<catalog_dir>/{builtin_call,udf_lambda}.json` into a
    `name -> entry` dict."""
    path = catalog_dir / f"{name}.json"
    return {entry["name"]: entry for entry in json.loads(path.read_text())["entries"]}


def lookup_lib_entries(pair: dict, catalog_dir: Path) -> tuple[dict, dict]:
    """Return `(builtin_call_entry, udf_lambda_entry)` from the per-kind
    library JSONs sitting next to `pairs_lean.json` in `catalog_dir`.
    Raises KeyError with a clear message if either name is missing."""
    catalog_dir = Path(catalog_dir)
    name = pair["name"]
    builtin = _load_lib(catalog_dir, "builtin_call").get(name)
    udf = _load_lib(catalog_dir, "udf_lambda").get(name)
    missing = [
        kind
        for kind, entry in (("builtin_call", builtin), ("udf_lambda", udf))
        if entry is None
    ]
    if missing:
        raise KeyError(
            f"pair {name!r} missing library entry under {catalog_dir} "
            f"for: {missing}"
        )
    return builtin, udf  # type: ignore[return-value]


def _out_of_scope_names(catalog_dir: Path) -> set[str]:
    """Names the scope pre-step judged out of scope, read from
    `<catalog_dir>/scope_verdicts.json` (a frozen candidate-generation
    scope-pass output shipped alongside the catalog). Only explicit `in_scope: false`
    verdicts gate; missing file or judge errors (`in_scope: null`) drop
    nothing, so the col_types fallback below stays authoritative when no
    scope pass has been run."""
    path = catalog_dir / "scope_verdicts.json"
    if not path.exists():
        return set()
    data = json.loads(path.read_text())
    return {v["name"] for v in data.get("verdicts", []) if v.get("in_scope") is False}


def _pairs_path(catalog_dir: Path) -> Path:
    """Resolve the pairs file: `pair.json` (new catalogs) or
    `pairs_lean.json` (legacy). Prefers `pair.json` when both exist."""
    for fname in ("pair.json", "pairs_lean.json"):
        candidate = catalog_dir / fname
        if candidate.exists():
            return candidate
    raise FileNotFoundError(f"no pair.json / pairs_lean.json under {catalog_dir}")


def load_trials(catalog_dir: Path) -> list[dict]:
    """Load every in-scope trial (pair) from the catalog directory.

    Reads `pair.json` (or legacy `pairs_lean.json`), top-level `pairs`.
    Entries flagged
    `skipped: True` or `duplicate_of` are dropped (aggdecomp convention,
    kept here as a hook for future use even though the current UDF
    catalog ships neither). Pairs whose `col_types` length falls
    outside 1..4 are dropped — the Lean framework represents up to
    four argument columns.

    On top of that mechanical filter, any pair the agentic scope
    pre-step marked out of scope (see `_out_of_scope_names`) is dropped,
    so float / otherwise-unrepresentable pairs never reach an arm. When
    `scope_verdicts.json` is absent the scope gate is a no-op and only
    the col_types rule applies."""
    data = json.loads(_pairs_path(catalog_dir).read_text())
    pairs = list(data.get("pairs", []))
    out_of_scope = _out_of_scope_names(catalog_dir)
    return [
        p
        for p in pairs
        if not p.get("skipped")
        and not p.get("duplicate_of")
        and 1 <= len(p.get("col_types", [])) <= 4
        and p["name"] not in out_of_scope
    ]


def trial_stem(pair: dict) -> str:
    """Canonical filename stem — the pair name itself, which is already
    unique across the UDF catalog (one pair = one builtin_call entry =
    one udf_lambda entry, all keyed by the same snake-cased name)."""
    return pair["name"]


def add_trial_cli_arg(group: argparse._MutuallyExclusiveGroup) -> None:
    """Register UDF's single-trial selector flag on the runner's
    mutually exclusive `--pair | --all` group."""
    group.add_argument(
        "--pair",
        help="single pair name (must exist in --catalog (pair.json))",
    )


def parse_trial_cli_arg(args: argparse.Namespace) -> dict:
    """Parse the `--pair <name>` flag value into a trial dict by
    looking the name up in the catalog. Called by the runner only when
    `--all` was not chosen."""
    catalog_dir = Path(args.catalog)
    pairs = json.loads(_pairs_path(catalog_dir).read_text()).get("pairs", [])
    for pair in pairs:
        if pair["name"] == args.pair:
            return pair
    raise SystemExit(
        f"pair {args.pair!r} not found in {_pairs_path(catalog_dir)} "
        f"(catalog has {len(pairs)} pairs)"
    )
