"""Task-prompt assembly for Subsump proof_agent runs.

Three modes share the same base prose; each appends a mode-specific
addendum:

  - baseline        : no addendum.
  - guide           : 2-step structural hint (op-local bag law + lift to
                      pipeline) without naming the project meta-theorem.
  - template_bundle : 3-step plan naming the bundled presentation — the
                      `SubsumpSpec` struct and its `replace` dot-notation
                      method in `LeanDBProof.PropertySkeleton.Bundle.Subsump`.

For Subsump a trial pairs a DataFrame operator with a *bag (multiset)
relation* between the input rows and the output rows — the row-level
counterpart of Card's cardinality relations. The agent must render the
operator as a `Pipeline` suffix built from `Basic` constructors, state
the relation as `rel : InputKind.toType → Out → Prop` (input data ↔
output data), prove the op-local bag invariant, and lift it to an
arbitrary pipeline prefix.
"""

from __future__ import annotations

from pathlib import Path

from .catalog import lookup_lib_entries

_TASK_PROSE_HEAD = """\
## Task

You are given a DataFrame **operator** and a **bag (multiset) relation** (named below). Produce a complete Lean 4 source file proving the following claim:

  Take an arbitrary input and an arbitrary workload prefix. Running the prefix yields a database `D`; the operator then runs on `D`. The named relation holds between `D`'s rows and the operator's output rows — `BagRel(D, execute(D, op))`. The relation compares the two as multisets (`List.Perm` / `List.Subperm` / a `flatMap`/`map` image, etc.), not by order.

The relevant framework lives in `LeanDBProof.Basic` — outline it with the MCP tools to find what you need:

  - `DFOp` / `Action` with `runDFOp` / `runAction` — the named operator is a constructor of one of these.
  - `Pipeline` with `Pipeline.nil`, `.consOp`, `.consAction`, the infix `+++` (append a suffix to a workload), and `runPipeline` (run a workload on an input).
  - `Database` is `List (Row …)`; multiset comparison is `List.Perm` (`≃`/`~`) and `List.Subperm`.

The operator and relation are described below.
"""

_SOUNDNESS_GUARD = """\
The proof must non-trivially reflect the named operator and relation. A proof that elaborates only because the relation is vacuous (e.g. it relates any two databases), or because the relation was weakened (a `Subperm` where the named relation is a `Perm`, a dropped conjunct, a projection that discards the rows being compared), does not count. Use the genuine `DFOp` / `Action` constructor named in the pair — no behaviour-equivalent stand-in — with the operator's own parameters (a predicate, a key, an array/value extractor, …) left as free variables, not pinned to constants. Accept the framework primitive's null-handling convention as-is.
"""

_TASK_PROSE_TAIL = """\
Submit the complete source with submit_proof once it elaborates.
"""

_GUIDE_ADDENDUM = """\
## Proof structure

The proof proceeds in two stages.

  Step 1 — Operator-local bag law.
    First prove the relation for the operator applied directly to an arbitrary concrete database `db`: the named multiset relation holds between `db`'s rows and the operator's output on `db`. Unfold the operator's `run*` definition to expose the output `List`, then close it with the matching standard-library lemma (`List.Perm.refl`, `List.filter_sublist`/`Subperm`, `List.Perm` of a `map`/`flatMap` image, …). This is the core mathematical content.

  Step 2 — Lift to an arbitrary prefix.
    Using Step 1, show the same relation holds when `db` is the output of an arbitrary workload prefix run on some input — i.e. the operator appended to the prefix. This lifted statement is the corollary the task asks for; submit it with submit_proof.
"""

_TEMPLATE_BUNDLE_ADDENDUM = """\
## Proof plan

You have access to one project meta-theorem file that packages the bag lift in *bundled* form: `LeanDBProof.PropertySkeleton.Bundle.Subsump`. Open it with `lean_file_outline` to see its exact statements. It defines a structure `SubsumpSpec InputKind Out` with three fields:

  - `op` — the operator as a workload suffix (`Pipeline`): a single DFOp `.consOp dfOp .nil`, a single Action `.consAction action .nil`, or a composite.
  - `rel : InputKind.toType → Out → Prop` — the named bag relation between the input database and `op`'s output.
  - `inv` — the op-local invariant `∀ d, rel d (runPipeline op d)` — the bag law for `op` alone, on an arbitrary database `d`.

and a method `SubsumpSpec.replace` whose result *is* the Pipeline-level corollary: applied to a spec and a `(pre, input)`, it yields the named relation between the prefix's output `runPipeline pre input` and the output after appending `op`.

The structure of your proof is therefore:

  (a) Construct the concrete `op` and `rel` for this pair in Lean.
  (b) Prove the op-local bag invariant for them — this is the `inv` field the structure asks for.
  (c) Bundle (a)+(b) into one term `<name> : SubsumpSpec …` (fields `op`, `rel`, `inv`).
  (d) Write the file's final theorem — the Pipeline-level corollary the Task states, universally quantified over `pre` and `input` — with `<name>.replace pre input` as its one-line proof body, then submit_proof.
"""

_MODE_ADDENDA: dict[str, str] = {
    "baseline": "",
    "guide": _GUIDE_ADDENDUM,
    "template_bundle": _TEMPLATE_BUNDLE_ADDENDUM,
}


def _pair_bullet(pair: dict, catalog_dir: Path) -> str:
    """Format the operator (its name) and the bag relation (its generic
    natural-language description) as a markdown bullet list appended to
    the base prose. The catalog's internal `bag_rel` key and the Lean
    `lean_expr` instances are deliberately withheld — the relation is
    conveyed in generic terms and the agent renders the Lean encoding
    itself (the baseline arm is a genuine discovery control)."""
    op, rel = lookup_lib_entries(pair, catalog_dir)
    return (
        "## This pair\n\n"
        f"- **operator** = `{pair['op']}` — {op.get('description', '').strip()}\n"
        f"- **bag relation** — {rel.get('description', '').strip()}\n"
    )


def task_prompt(
    pair: dict,
    mode: str,
    *,
    catalog_dir: Path,
    include_soundness_guard: bool = True,
) -> str:
    """Compose the full task prompt for one (pair, mode) trial.
    `mode` must be one of "baseline", "guide",
    "template_bundle".
    `catalog_dir` is the directory containing op/bag_rel.json the pair's
    component names index into.
    `include_soundness_guard` keeps the anti-vacuity + genuine-operator
    prose; pass `False` (CLI `--no-soundness-guard`) to drop it."""
    if mode not in _MODE_ADDENDA:
        raise ValueError(
            f"unknown mode {mode!r} — expected one of {sorted(_MODE_ADDENDA)}"
        )
    sections = [_TASK_PROSE_HEAD.rstrip()]
    if include_soundness_guard:
        sections.append(_SOUNDNESS_GUARD.rstrip())
    sections.append(_TASK_PROSE_TAIL.rstrip())
    sections.append(_pair_bullet(pair, catalog_dir).rstrip())
    addendum = _MODE_ADDENDA[mode]
    if addendum:
        sections.append(addendum.rstrip())
    return "\n\n".join(sections) + "\n"
