"""Task-prompt assembly for AggDecomp proof_agent runs.

Three modes share the same base prose; each appends a mode-specific
addendum:

  - baseline        : no addendum.
  - guide           : 2-step structural hint (per-DB law + lift to
                      pipeline).
  - template_bundle : 3-step plan naming the bundled presentation — the
                      `DecompTriple` struct and its `replace` dot-notation
                      method in `LeanDBProof.PropertySkeleton.Bundle.Decomp`.

The base prose drops the step2-era references to `lean_refs` dumps and
to the step2 file location / namespace — the agent discovers the
project surface through MCP tools and writes a free-form Lean source
that `submit_proof` elaborates."""

from __future__ import annotations

from pathlib import Path

from .catalog import lookup_lib_entries

_TASK_PROSE_HEAD = """\
## Task

You are given a triplet of three names below: an aggregator, a recombine function, and a relation. Produce a complete Lean 4 source file that proves the following claim:

  For any prefix pipeline `pre` producing a database, any initial input, and any partition key, the named relation holds between
    (a) the global aggregator output: `runExpr aggregator (runPipeline pre input)`
    (b) the recombined per-group output: `recombine` applied to the output of the prefix pipeline extended by `groupBy key` followed by `agg aggregator` on the same input.

You must define, in the file:

  1. Two `Schema`s: `AggSchema` (the aggregator's output row schema) and `RecombineSchema` (the recombine's output row schema). These may coincide or differ — e.g. for `avg`, `AggSchema` could carry a single numeric average and `RecombineSchema` could carry a `(min, max)` pair envelope of per-group averages.
  2. The aggregator as `Expr (Database RowSchema) (Row AggSchema)`, built from the LeanDBProof `Expr` primitives. Keep `RowSchema` as a free `Schema` variable; if the aggregator targets a particular column, parametrize it by a `colName` argument. Likewise, when the primitive is polymorphic over a value type `α` with typeclass constraints (e.g. `[AddCommMonoid α]`), keep `α` free and carry those constraints.
  3. The recombine as a Lean function `Database (KeySchema ⊕ AggSchema) → Row RecombineSchema` that consumes the per-group rows (each carrying the group key under `KeySchema` and the per-group aggregator output under `AggSchema`) and produces one combined row in `RecombineSchema`.
  4. The relation as a `Prop` between the global aggregator result (`Option (Row AggSchema)`, since `runExpr` is `Option`-lifted) and the recombine output (`Row RecombineSchema`).
  5. One Lean theorem whose statement is universally quantified over the prefix pipeline `pre`, the initial input `input`, the partition key `key`, and any implicit `Schema`s / column types, asserting the named relation between
       (a) the global aggregator output `runExpr aggregator (runPipeline pre input)`, and
       (b) `recombine` applied to the output of the prefix pipeline extended by `groupBy key` followed by `agg aggregator`.
     Any helper lemmas may be declared and fully proved inline in the same file.
"""

_SOUNDNESS_GUARD = """\
The definitions must non-trivially reflect the semantics named in the triplet. A proof that elaborates only because the theorem statement reduces to a tautology after unfolding (the aggregator's output schema carries no data, the relation accepts any pair, etc.) does not count.

The aggregator must be built from the framework's `Expr` constructors — see the `Expr` inductive in the project (outline `Basic.lean` for the full list). Do **not** wrap an opaque Lean function with `Expr.udf`: that hides the operation from the framework, so the corollary collapses to a self-equation rather than a claim about the named operation. Accept the framework primitive's null/identity convention as-is — do not add `ifThenElse` wrappers to force a different convention (e.g. PySpark-style NULL on empty).
"""

_TASK_PROSE_TAIL = """\
Submit the complete source with submit_proof once it elaborates.
"""

_GUIDE_ADDENDUM = """\
## Proof structure

The proof proceeds in two stages.

  Step 1 — Per-database decomposition.
    Define the concrete `aggregator`, `recombine`, and `relation` that this corollary names. Then prove: for every concrete database `db`,

        relation(aggregator(db), recombine(per_group_aggregates))

    where `per_group_aggregates` is the list obtained by partitioning `db` by `key` (using `Database.groupBy`) and applying `aggregator` to each resulting sub-database. This is the core mathematical content.

  Step 2 — Lift to an arbitrary pipeline prefix.
    Using Step 1, show the same relation holds whenever `db` is the output of an arbitrary prefix pipeline `pre` applied to some initial input — i.e. when the `groupBy + agg` operators are appended to `pre` and the whole thing is run. This lifted statement is the corollary the task asks for; submit it with submit_proof.
"""

_TEMPLATE_BUNDLE_ADDENDUM = """\
## Proof plan

You have access to one project meta-theorem file that packages the decomposition lift in *bundled* form: `LeanDBProof.PropertySkeleton.Bundle.Decomp`. Open it with `lean_file_outline` to see its exact statements. It defines a structure `DecompTriple RowSchema AggSchema RecombSchema` with fields `agg`, `recombine`, `rel`, and `decomp` (the per-database decomposition law), and a method `DecompTriple.replace` whose result *is* the Pipeline-level corollary: applied to a triple and a `(key, pre, input)`, it yields the named relation between the global aggregator output and the recombined per-group output.

The structure of your proof is therefore:

  (a) Construct the concrete `aggregator`, `recombine`, and `relation` for this triplet in Lean.
  (b) Prove the per-database decomposition law for them — this is the `decomp` field the structure asks for.
  (c) Bundle (a)+(b) into one term `<name> : DecompTriple …` (fields `agg`, `recombine`, `rel`, `decomp`).
  (d) Write the file's final theorem — the Pipeline-level corollary universally quantified over `pre`, `input`, `key` (item 5 of the Task) — with `<name>.replace key pre input` as its one-line proof body, then submit_proof.
"""

_MODE_ADDENDA: dict[str, str] = {
    "baseline": "",
    "guide": _GUIDE_ADDENDUM,
    "template_bundle": _TEMPLATE_BUNDLE_ADDENDUM,
}


def _triplet_bullet(triplet: dict, catalog_dir: Path) -> str:
    """Format the triplet (names + descriptions) as a markdown bullet
    list appended to the base prose so the agent knows which concrete
    triplet to instantiate."""
    agg, rec, rel = lookup_lib_entries(triplet, catalog_dir)
    return (
        "## This triplet\n\n"
        f"- **aggregator** = `{triplet['aggregator']}` — "
        f"{agg.get('description', '').strip()}\n"
        f"- **recombine** = `{triplet['recombine']}` — "
        f"{rec.get('description', '').strip()}\n"
        f"- **relation** = `{triplet['relation']}` — "
        f"{rel.get('description', '').strip()}\n"
    )


def task_prompt(
    triplet: dict,
    mode: str,
    *,
    catalog_dir: Path,
    include_soundness_guard: bool = True,
) -> str:
    """Compose the full task prompt for one (triplet, mode) pair.
    `mode` must be one of "baseline", "guide",
    "template_bundle".
    `catalog_dir` is the directory containing aggregator/recombine/
    relation.json the triplet's names index into.
    `include_soundness_guard` keeps the anti-vacuity + build-from-`Expr`
    prose; pass `False` (CLI `--no-soundness-guard`) to drop it."""
    if mode not in _MODE_ADDENDA:
        raise ValueError(
            f"unknown mode {mode!r} — expected one of {sorted(_MODE_ADDENDA)}"
        )
    sections = [_TASK_PROSE_HEAD.rstrip()]
    if include_soundness_guard:
        sections.append(_SOUNDNESS_GUARD.rstrip())
    sections.append(_TASK_PROSE_TAIL.rstrip())
    sections.append(_triplet_bullet(triplet, catalog_dir).rstrip())
    addendum = _MODE_ADDENDA[mode]
    if addendum:
        sections.append(addendum.rstrip())
    return "\n\n".join(sections) + "\n"
