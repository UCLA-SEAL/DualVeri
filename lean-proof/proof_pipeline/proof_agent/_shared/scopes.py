"""Per-mode file-scope helpers for proof_agent runs.

Each helper returns a tuple of lowercase substrings to feed into
`proof_pipeline.proof_agent.lean_mcp_agent.RunConfig.forbidden_substrings`.
The agent's guard
silently filters those entries out of `project_tree` and rejects tool
calls (including `submit_proof(lean_code=...)`) whose arguments contain
any of them — so the agent never even learns that the hidden files
exist.

Helpers are cross-MP. The framework meta-theorems live under
`LeanDBProof/PropertySkeleton/{Raw,Bundle}/<module>.lean`. The MP label
the runner passes is not the file stem — `udf` is the UDF skeleton and
`aggdecomp` is the Decomp skeleton — so `template_scope(mp)` maps the label to
its Raw module and keeps only that one file accessible (hiding the
sibling `Bundle/` presentation), while `template_bundle_scope(mp)` is
the mirror arm: it keeps only the label's `Bundle/` module and hides the
whole `Raw/` presentation."""

from __future__ import annotations

_MP_TO_RAW_MODULE = {
    "hoe": "hoe",
    "udf": "udf",
    "aggdecomp": "decomp",
    "card": "card",
    "subsump": "subsump",
}

_ALL_RAW_MODULES = ("hoe", "udf", "decomp", "card", "subsump")

_MP_TO_BUNDLE_MODULE = {
    "hoe": "hoe",
    "udf": "udf",
    "aggdecomp": "decomp",
    "card": "card",
    "subsump": "subsump",
}

_ALL_BUNDLE_MODULES = ("hoe", "udf", "decomp", "card", "subsump")


def baseline_scope() -> tuple[str, ...]:
    """Block the worked answers (`Corollary/*`), the entire framework
    skeleton namespace (`PropertySkeleton/*`, both Raw and Bundle plus
    the umbrella), and the Examples module (concrete demo schemas/data
    are navigation noise for the framework-discovery task). The agent
    gets only `Basic` / `Lemma/*` and must derive every decomposition
    fact from scratch."""
    return ("corollary", "propertyskeleton", "examples")


def guide_scope() -> tuple[str, ...]:
    """Same files as baseline. Guide mode only changes the task prompt
    (a structural hint), not the file scope."""
    return baseline_scope()


def groupby_lemmas_block() -> tuple[str, ...]:
    """Ablation add-on: hide everything in `Lemma/GroupBy.lean` — the file
    itself (project_tree + reads) and every lemma it defines (search /
    outline output and submitted code). Append to any base scope via the
    `--hide-groupby` flag; off by default so the baseline control arm is
    unchanged.

    Why a name block, not just a path block: GroupBy's lemmas reach the
    agent through `import LeanDBProof.Lemma` (umbrella, pulls GroupBy
    transitively) as well as `import LeanDBProof.Lemma.GroupBy`, so
    blocking the path/import alone leaks them. The `groupby_` substring
    catches every `groupBy_*` lemma name plus `skipNullColumn_groupBy_perm`
    in both tool output and any `submit_proof` code, while leaving the
    `Database.groupBy` / `DFOp.groupBy` *operation* (no trailing
    underscore) usable to state the theorem. `exists_perm_skipNull_pair_append`
    is the one engine helper not named `groupBy_*`, so it is listed
    explicitly. `skipNullColumn_eq` (a `rfl` unfold, pure plumbing) is
    intentionally left available.

    Collateral: `Pipeline.lean`'s `DFOp_groupBy_equiv_of_funext` also
    matches `groupby_` and becomes unavailable — acceptable (a groupBy
    helper, unused by these trials)."""
    return (
        "lemma/groupby",
        "groupby_",
        "exists_perm_skipnull",
    )


def template_scope(mp: str) -> tuple[str, ...]:
    """Allow only `PropertySkeleton/Raw/<module>.lean` for the target MP
    (where its meta-theorem lives); block every other PropertySkeleton
    module — the sibling Raw modules (including `hoe`), the entire
    `Bundle/` tree, and the umbrella `PropertySkeleton.lean` — plus the
    entire Corollary tree and the Examples module (demo noise, see
    baseline_scope)."""
    label = mp.lower()
    try:
        target = _MP_TO_RAW_MODULE[label]
    except KeyError:
        raise ValueError(
            f"unknown MP label {mp!r} — expected one of " f"{sorted(_MP_TO_RAW_MODULE)}"
        ) from None
    other_modules = tuple(m for m in _ALL_RAW_MODULES if m != target)
    return (
        "corollary",
        "propertyskeleton.lean",
        "propertyskeleton/bundle",
        *(f"propertyskeleton/raw/{m}" for m in other_modules),
        "examples",
    )


def template_bundle_scope(mp: str) -> tuple[str, ...]:
    """Allow only `PropertySkeleton/Bundle/<module>.lean` for the target
    MP (where its bundled struct + dot-notation lift methods live —
    `UdfPair.rewrite<Op>` for `udf`, `DecompTriple.replace` for
    `decomp`); block every other PropertySkeleton module — the **entire
    `Raw/` tree** (including the target MP's own Raw meta-theorem, which
    the Bundle method wraps internally and the agent never needs to
    name), the sibling Bundle modules (including `hoe`), and the umbrella
    `PropertySkeleton.lean` — plus the entire Corollary tree and the
    Examples module (demo noise, see baseline_scope).

    Only the `Bundle/` presentation of the target MP is visible; the whole
    `Raw/` presentation, the sibling Bundle modules, and the umbrella are
    all hidden."""
    label = mp.lower()
    try:
        target = _MP_TO_BUNDLE_MODULE[label]
    except KeyError:
        raise ValueError(
            f"unknown MP label {mp!r} — expected one of "
            f"{sorted(_MP_TO_BUNDLE_MODULE)}"
        ) from None
    other_modules = tuple(m for m in _ALL_BUNDLE_MODULES if m != target)
    return (
        "corollary",
        "propertyskeleton.lean",
        "propertyskeleton/raw",
        *(f"propertyskeleton/bundle/{m}" for m in other_modules),
        "examples",
    )
