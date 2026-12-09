"""HOE trial catalog loading + library lookup + CLI hooks.

This module is the HOE half of the `mp_module` protocol consumed by
`proof_pipeline.proof_agent._shared.runner.run_mode_cli` — see that file's
docstring for the full attribute list. Concretely, this module exposes
the catalog reader (`load_trials`), the canonical filename stem
(`trial_stem`), and the MP-specific single-trial CLI parser
(`add_trial_cli_arg` / `parse_trial_cli_arg`) for the runner.

For HOE a "trial" is the `(lhs, rhs)` HOE rewrite *pair* the on-disk
catalog ships under `pair.json`, so `parse_trial_cli_arg` interprets
the runner's `--pair <name>` flag as one such pair (resolved against
the catalog file).

Arity is trivial for HOE: every pair reads the single nullable-int
array column `arr` (`col_types = ["array<int>"]`), so there is no
multi-column skeleton question — the in/out decision is delegated
entirely to the scope pre-step (`scope_verdicts.json`, written by
`proof_pipeline/candidate_generation/hoe/build_new_catalog.py`).
"""

from __future__ import annotations

import argparse
import json
from functools import lru_cache
from pathlib import Path

MP_LABEL = "hoe"

_REPO_ROOT = Path(__file__).resolve().parents[4]

DEFAULT_CATALOG_DIR = (
    _REPO_ROOT / "proof_pipeline" / "candidate_generation" / "hoe" / "catalog"
)


@lru_cache(maxsize=None)
def _load_lib(catalog_dir: Path, name: str) -> dict[str, dict]:
    """Load `<catalog_dir>/{lhs_expr,rhs_expr}.json` into a
    `name -> entry` dict."""
    path = catalog_dir / f"{name}.json"
    return {entry["name"]: entry for entry in json.loads(path.read_text())["entries"]}


def lookup_lib_entries(pair: dict, catalog_dir: Path) -> tuple[dict, dict]:
    """Return `(lhs_expr_entry, rhs_expr_entry)` from the per-kind
    library JSONs sitting next to `pair.json` in `catalog_dir`.
    Raises KeyError with a clear message if either name is missing."""
    catalog_dir = Path(catalog_dir)
    name = pair["name"]
    lhs = _load_lib(catalog_dir, "lhs_expr").get(name)
    rhs = _load_lib(catalog_dir, "rhs_expr").get(name)
    missing = [
        kind for kind, entry in (("lhs_expr", lhs), ("rhs_expr", rhs)) if entry is None
    ]
    if missing:
        raise KeyError(
            f"pair {name!r} missing library entry under {catalog_dir} "
            f"for: {missing}"
        )
    return lhs, rhs  # type: ignore[return-value]


def _out_of_scope_names(catalog_dir: Path) -> set[str]:
    """Names the scope pre-step judged out of scope, read from
    `<catalog_dir>/scope_verdicts.json` (written by
    `proof_pipeline/candidate_generation/hoe/build_new_catalog.py`). Only explicit
    `in_scope: false` verdicts gate; a missing file drops nothing."""
    path = catalog_dir / "scope_verdicts.json"
    if not path.exists():
        return set()
    data = json.loads(path.read_text())
    return {v["name"] for v in data.get("verdicts", []) if v.get("in_scope") is False}


def _pairs_path(catalog_dir: Path) -> Path:
    """Resolve the pairs file (`pair.json`)."""
    candidate = catalog_dir / "pair.json"
    if candidate.exists():
        return candidate
    raise FileNotFoundError(f"no pair.json under {catalog_dir}")


def load_trials(catalog_dir: Path) -> list[dict]:
    """Load every in-scope trial (pair) from the catalog directory.

    Reads `pair.json`, top-level `pairs`. Entries flagged
    `skipped: True` or `duplicate_of` are dropped (aggdecomp convention, kept
    here as a hook for future use even though the current HOE catalog
    ships neither). Any pair the scope pre-step marked out of scope
    (see `_out_of_scope_names`) is dropped, so pairs that need a
    missing Expr primitive (array_sort / aggregate / zip_with / ...)
    or element-level modulo never reach an arm."""
    data = json.loads(_pairs_path(catalog_dir).read_text())
    pairs = list(data.get("pairs", []))
    out_of_scope = _out_of_scope_names(catalog_dir)
    return [
        p
        for p in pairs
        if not p.get("skipped")
        and not p.get("duplicate_of")
        and p["name"] not in out_of_scope
    ]


def trial_stem(pair: dict) -> str:
    """Canonical filename stem — the pair name itself, which is already
    unique across the HOE catalog (one pair = one lhs_expr entry = one
    rhs_expr entry, all keyed by the same snake-cased name)."""
    return pair["name"]


def add_trial_cli_arg(group: argparse._MutuallyExclusiveGroup) -> None:
    """Register HOE's single-trial selector flag on the runner's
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
