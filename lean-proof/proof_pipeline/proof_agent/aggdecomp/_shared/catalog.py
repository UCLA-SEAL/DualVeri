"""AggDecomp trial catalog loading + name-library lookup + CLI hooks.

This module is the AggDecomp half of the `mp_module` protocol consumed by
`proof_pipeline.proof_agent._shared.runner.run_mode_cli` — see that file's
docstring for the full attribute list. Concretely, this module exposes
the catalog reader (`load_trials`), the canonical filename stem
(`trial_stem`), and the MP-specific single-trial CLI parser
(`add_trial_cli_arg` / `parse_trial_cli_arg`) for the runner.

For AggDecomp a "trial" is the `(aggregator, recombine, relation)` triplet
the on-disk catalog ships, so `parse_trial_cli_arg` interprets the
runner's `--triplet a,b,c` flag as one such triple.



The AggDecomp catalog ships a triplets file plus three per-kind library files
under one directory. Two on-disk shapes are supported:

  (1) Generalized catalog (`triplet.json` with top-level `entries`):
      each entry is one of
        - full triplet:        {aggregator, recombine, relation,
                                round_number, round_name, md_file, ...}
        - duplicate:           same plus {duplicate_of, duplicate_reason}
        - skipped:             {round_number, round_name, skipped: True,
                                skip_reason, ...} — no aggregator/recombine/
                                relation; this loader drops these.

  (2) Legacy catalog (`triplets_lean.json` / `triplets.json` with
      top-level `triplets`): each entry is a full triplet of the older
      shape {aggregator, recombine, relation, source, T_a, T_r}.

For each aggregator/recombine/relation name, the per-kind library JSON
(`aggregator.json`, `recombine.json`, `relation.json`) sits next to the
triplets file and gives a human description used in the per-triplet
prompt bullet. Name spaces are disjoint between catalog directories,
so lookups must always be scoped to the catalog the triplet came from."""

from __future__ import annotations

import argparse
import json
from functools import lru_cache
from pathlib import Path

MP_LABEL = "aggdecomp"

_REPO_ROOT = Path(__file__).resolve().parents[4]

DEFAULT_CATALOG_DIR = (
    _REPO_ROOT / "proof_pipeline" / "candidate_generation" / "aggdecomp" / "catalog"
)


@lru_cache(maxsize=None)
def _load_lib(catalog_dir: Path, name: str) -> dict[str, dict]:
    """Load `<catalog_dir>/{aggregator,recombine,relation}.json` into a
    `name -> entry` dict."""
    path = catalog_dir / f"{name}.json"
    return {entry["name"]: entry for entry in json.loads(path.read_text())["entries"]}


def lookup_lib_entries(triplet: dict, catalog_dir: Path) -> tuple[dict, dict, dict]:
    """Return `(aggregator_entry, recombine_entry, relation_entry)` from
    the per-kind library JSONs sitting next to the triplets file in
    `catalog_dir`. Raises KeyError with a clear message if any name is
    missing."""
    catalog_dir = Path(catalog_dir)
    agg = _load_lib(catalog_dir, "aggregator").get(triplet["aggregator"])
    rec = _load_lib(catalog_dir, "recombine").get(triplet["recombine"])
    rel = _load_lib(catalog_dir, "relation").get(triplet["relation"])
    missing = [
        kind
        for kind, entry in (
            ("aggregator", agg),
            ("recombine", rec),
            ("relation", rel),
        )
        if entry is None
    ]
    if missing:
        raise KeyError(
            f"triplet {triplet} missing library entry under {catalog_dir} "
            f"for: {missing}"
        )
    return agg, rec, rel  # type: ignore[return-value]


def load_trials(catalog_dir: Path) -> list[dict]:
    """Load every trial (triplet) from the catalog directory. Tries
    `triplet.json` (generalized catalog; entries under `entries`) first,
    then `triplets_lean.json` / `triplets.json` (legacy; entries under
    `triplets`).

    Entries flagged `skipped: True` are dropped — they carry no
    aggregator/recombine/relation triple and cannot be run. Entries
    flagged with `duplicate_of` are also dropped — they share their
    semantic content with the referenced canonical entry and would
    only inflate the run. Entries with `in_scope: False` are dropped
    too — the Lean framework cannot faithfully express them (a missing
    `in_scope` field defaults to in-scope)."""
    for filename, item_key in (
        ("triplet.json", "entries"),
        ("triplets_lean.json", "triplets"),
        ("triplets.json", "triplets"),
    ):
        path = catalog_dir / filename
        if path.exists():
            data = json.loads(path.read_text())
            items = list(data.get(item_key, []))
            return [
                t
                for t in items
                if not t.get("skipped")
                and not t.get("duplicate_of")
                and t.get("in_scope", True)
            ]
    raise FileNotFoundError(
        f"no triplet.json / triplets_lean.json / triplets.json under " f"{catalog_dir}"
    )


def trial_stem(triplet: dict) -> str:
    """Canonical filename stem `<aggregator>__<recombine>__<relation>`.
    Matches the existing `proof_pipeline/step2/aggdecomp` convention so artifacts
    can be cross-referenced between arms by triplet key."""
    return (
        f"{triplet['aggregator']}__"
        f"{triplet['recombine']}__"
        f"{triplet['relation']}"
    )


def add_trial_cli_arg(group: argparse._MutuallyExclusiveGroup) -> None:
    """Register AggDecomp's single-trial selector flag on the runner's
    mutually exclusive `--triplet | --all` group."""
    group.add_argument(
        "--triplet",
        help="single triplet `aggregator,recombine,relation`",
    )


def parse_trial_cli_arg(args: argparse.Namespace) -> dict:
    """Parse the `--triplet a,b,c` flag value into a trial dict.
    Called by the runner only when `--all` was not chosen."""
    parts = [p.strip() for p in args.triplet.split(",")]
    if len(parts) != 3 or any(not p for p in parts):
        raise SystemExit(
            f"--triplet must be `aggregator,recombine,relation` "
            f"(got {args.triplet!r})"
        )
    return {"aggregator": parts[0], "recombine": parts[1], "relation": parts[2]}
