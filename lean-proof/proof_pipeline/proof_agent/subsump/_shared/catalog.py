"""Subsump trial catalog loading + name-library lookup + CLI hooks.

This module is the Subsump half of the `mp_module` protocol consumed by
`proof_pipeline.proof_agent._shared.runner.run_mode_cli` — see that file's
docstring for the full attribute list. Concretely, this module exposes
the catalog reader (`load_trials`), the canonical filename stem
(`trial_stem`), and the MP-specific single-trial CLI parser
(`add_trial_cli_arg` / `parse_trial_cli_arg`) for the runner.

For Subsump a "trial" is the `(op, bag_rel)` *pair* the on-disk catalog
ships under `pair.json` — a DataFrame operator paired with a bag
(multiset) relation between the input rows and the output rows (the
row-level counterpart of Card's cardinality relations). Structurally
this is AggDecomp/Card-shaped (round-derived catalog, component-composition
trial key, in-scope gate on the pair's own field), so this loader
mirrors them: there is no separate `scope_verdicts.json`; `load_trials`
gates directly on each pair's `in_scope` field (`not skipped and not
duplicate_of and in_scope`). `parse_trial_cli_arg` interprets the
runner's `--pair <op>,<bag_rel>` flag as one such pair (the two
component names, comma-separated), unique among runnable pairs.

The per-kind library JSONs (`op.json`, `bag_rel.json`) sit next to
`pair.json` and give, for each in-scope component, a human description
plus the Lean `lean_expr` (the `DFOp`/`Pipeline` instance for an op,
the `rel` predicate for a bag_rel) used by the per-trial prompt.
"""

from __future__ import annotations

import argparse
import json
from functools import lru_cache
from pathlib import Path

MP_LABEL = "subsump"

_REPO_ROOT = Path(__file__).resolve().parents[4]

DEFAULT_CATALOG_DIR = (
    _REPO_ROOT / "proof_pipeline" / "candidate_generation" / "subsump" / "catalog"
)


@lru_cache(maxsize=None)
def _load_lib(catalog_dir: Path, name: str) -> dict[str, dict]:
    """Load `<catalog_dir>/{op,bag_rel}.json` into a `name -> entry`
    dict."""
    path = catalog_dir / f"{name}.json"
    return {entry["name"]: entry for entry in json.loads(path.read_text())["entries"]}


def lookup_lib_entries(pair: dict, catalog_dir: Path) -> tuple[dict, dict]:
    """Return `(op_entry, bag_rel_entry)` from the per-kind library
    JSONs sitting next to `pair.json` in `catalog_dir`. Raises KeyError
    with a clear message if either name is missing."""
    catalog_dir = Path(catalog_dir)
    op = _load_lib(catalog_dir, "op").get(pair["op"])
    rel = _load_lib(catalog_dir, "bag_rel").get(pair["bag_rel"])
    missing = [kind for kind, entry in (("op", op), ("bag_rel", rel)) if entry is None]
    if missing:
        raise KeyError(
            f"pair {pair} missing library entry under {catalog_dir} for: {missing}"
        )
    return op, rel  # type: ignore[return-value]


def _pairs_path(catalog_dir: Path) -> Path:
    """Resolve the pairs file (`pair.json`)."""
    candidate = catalog_dir / "pair.json"
    if candidate.exists():
        return candidate
    raise FileNotFoundError(f"no pair.json under {catalog_dir}")


def load_trials(catalog_dir: Path) -> list[dict]:
    """Load every runnable trial (pair) from the catalog directory.

    Reads `pair.json`, top-level `pairs`. Mirrors AggDecomp/Card's gate:
    entries flagged `skipped: True` are dropped, entries with
    `duplicate_of` are dropped (they share semantic content with a
    canonical entry), and entries with `in_scope: False` are dropped
    (the Subsump skeleton cannot faithfully express them — a missing
    `in_scope` defaults to in-scope). No separate `scope_verdicts.json`
    is consulted."""
    data = json.loads(_pairs_path(catalog_dir).read_text())
    pairs = list(data.get("pairs", []))
    return [
        p
        for p in pairs
        if not p.get("skipped")
        and not p.get("duplicate_of")
        and p.get("in_scope", True)
    ]


def trial_stem(pair: dict) -> str:
    """Canonical filename stem `<op>__<bag_rel>` — the component
    composition, unique among runnable Subsump pairs. Mirrors AggDecomp/Card."""
    return f"{pair['op']}__{pair['bag_rel']}"


def add_trial_cli_arg(group: argparse._MutuallyExclusiveGroup) -> None:
    """Register Subsump's single-trial selector flag on the runner's
    mutually exclusive `--pair | --all` group."""
    group.add_argument(
        "--pair",
        help="single pair `op,bag_rel` (must exist in --catalog "
        "(pair.json) and be in scope)",
    )


def parse_trial_cli_arg(args: argparse.Namespace) -> dict:
    """Parse the `--pair op,bag_rel` flag value into a trial dict by
    looking the component pair up in the catalog. Called by the runner
    only when `--all` was not chosen."""
    parts = [p.strip() for p in args.pair.split(",")]
    if len(parts) != 2 or any(not p for p in parts):
        raise SystemExit(f"--pair must be `op,bag_rel` (got {args.pair!r})")
    op_name, rel_name = parts
    catalog_dir = Path(args.catalog)
    pairs = json.loads(_pairs_path(catalog_dir).read_text()).get("pairs", [])
    for pair in pairs:
        if pair["op"] == op_name and pair["bag_rel"] == rel_name:
            return pair
    raise SystemExit(
        f"pair {op_name!r},{rel_name!r} not found in "
        f"{_pairs_path(catalog_dir)} (catalog has {len(pairs)} pairs)"
    )
