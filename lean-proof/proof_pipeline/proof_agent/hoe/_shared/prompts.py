"""Task-prompt assembly for HOE proof_agent runs.

Three modes share the same base prose; each appends a mode-specific
addendum:

  - baseline        : no addendum.
  - guide           : 3-step structural hint (instantiate -> funcEq ->
                      per-op lift via the DFOp congruence lemmas)
                      without naming the project meta-theorem helpers.
  - template_bundle : 3-step plan naming the bundled presentation — the
                      `HoePair` struct and its `rewrite<Op>` dot-notation
                      methods in `LeanDBProof.PropertySkeleton.Bundle.HOE`.

The base prose tells the agent the required artifact shape (Lhs / Rhs
Expr definitions + one Pipeline-level corollary per applicable op —
the intermediate column-level `funcEq` lemma is only surfaced by the
guide / template_bundle addenda, mirroring UDF) and explicitly enumerates the
applicable ops for this trial's `(α, β)` Expr shape, so the agent does
not have to discover the helper-applicability rule itself.

HOE-vs-UDF prompt difference: both sides of an HOE pair are Spark
builtin higher-order/array expressions, so `Expr.udf` is banned on
BOTH sides (UDF allows it on exactly one side).
"""

from __future__ import annotations

from pathlib import Path

from .catalog import lookup_lib_entries

_ALPHA = "List (Option Int)"

_OPTION_NAT_PAIRS = frozenset(
    {
        "array_position_zero_double_reverse",
        "array_position_zero_flatten_singleton_transform",
        "array_position_zero_vs_predicate_transform_position",
    }
)


def _pair_shape(pair: dict) -> tuple[str, str]:
    """Return `(α, β)` Lean type names for the pair's `Expr α β`. α is
    always the array-column value type; β is `Bool` for boolean-valued
    pairs, `Option Nat` for the position-valued pairs, and `Nat`
    (sizes / counts) for every other int-valued pair."""
    if pair.get("output_type") == "bool":
        beta = "Bool"
    elif pair["name"] in _OPTION_NAT_PAIRS:
        beta = "Option Nat"
    else:
        beta = "Nat"
    return _ALPHA, beta


_OP_ORDER = (
    "withColumnUpdate",
    "filter",
    "withColumnAdd",
    "select",
    "orderBy",
    "groupBy",
    "dropDuplicates",
)


def _applicable_ops(beta: str) -> list[str]:
    """Return the per-op list applicable to an `Expr α β` slot:

    - `withColumnUpdate` always (schema's column type replaced by β)
    - `filter`           iff β = Bool
    - `withColumnAdd`    always
    - `select`           always
    - `orderBy`          always (Lean's [Ord β] instance assumed)
    - `groupBy`          always (decidable-key instance assumed)
    - `dropDuplicates`   always (decidable-key instance assumed)
    """
    beta_bool = beta == "Bool"
    enabled = {
        "withColumnUpdate": True,
        "filter": beta_bool,
        "withColumnAdd": True,
        "select": True,
        "orderBy": True,
        "groupBy": True,
        "dropDuplicates": True,
    }
    return [op for op in _OP_ORDER if enabled[op]]


_TASK_PROSE_HEAD = """\
## Task

You are given an (LHS, RHS) pair of equivalent PySpark higher-order/array column expressions below. Produce a complete Lean 4 source file that proves: under any surrounding `pre +++ ... +++ post` Pipeline context, swapping the LHS column expression for the RHS column expression at a single DataFrame operator preserves the Pipeline's end-to-end result.

**Framework primitives** — all of these live in `LeanDBProof.Basic` (outline `Basic.lean` once to see all signatures):

  - `inductive Expr (α β : Type)` with `noncomputable def runExpr : Expr α β → α → Option β`. The full constructor list for both sides is here.
  - `inductive DFOp (InputKind OutputKind : DataKind)`. The op names in "Applicable ops" below are constructors of `DFOp`.
  - `inductive Pipeline (In Out : Type)` with `Pipeline.nil`, `Pipeline.consOp`, the infix `+++` (`Pipeline.append`), and `noncomputable def runPipeline : Pipeline In Out → In → Out`.

You must define, in the file:

  1. `<name>Lhs : Expr α β`  — the LHS column expression, built **only** from `LeanDBProof.Basic.Expr` constructors (outline `Basic.lean` for the full list). `Expr.udf` is banned: wrapping a Lean function with `Expr.udf` hides the operation from the framework, and unlike the UDF meta-property both sides of this pair are Spark builtins. Accept each primitive's null / identity / domain convention as-is; where a Lean primitive's value convention differs from Spark's, render both sides under the same Lean convention so the equivalence claim is preserved.
  2. `<name>Rhs : Expr α β`  — the RHS column expression, under exactly the same rules. **Transcribe each side ONLY from its own PySpark expression. Do NOT define one side by copying, simplifying, or reusing the other side's definition — `<name>Lhs` and `<name>Rhs` must be authored independently so that `funcEq` proves a genuine coincidence of two separately-specified expressions, not a tautology.** If the two definitions end up syntactically identical because you simplified one side into the other, that is a soundness failure even when the file elaborates.
  3. **One Pipeline-level corollary per applicable op** (the list is given in the "Applicable ops" line below; depending on the pair's `β` there will be 6 or 7 of them). Each corollary states the `runPipeline` equality between two pipelines that differ at exactly one DFOp constructor — the LHS slot vs. the RHS slot — under arbitrary surrounding prefix and postfix pipelines.

The pair, its `(α, β)` shape, and the exact applicable-op list for this trial are spelled out below.

Submit the complete source with submit_proof once it elaborates.
"""


_GUIDE_ADDENDUM = """\
## Proof structure

The proof proceeds in three stages.

  Step 1 — Instantiate.
    Define `<name>Lhs` and `<name>Rhs : Expr α β`.

  Step 2 — Column-level equivalence.
    Prove `<name>_funcEq : <name>Lhs ≃ <name>Rhs` (`Expr.equiv`: semantic equivalence — same `runExpr` output on every input).

  Step 3 — Lift to Pipeline context, one op at a time.
    For each applicable op listed below, prove the `runPipeline`-equality between the two pipelines differing only at that DFOp slot. The `Lemma/Pipeline.lean` layer ships a `DFOp_<op>_equiv_of_funext` congruence lemma per op constructor (turning a pointwise column equality into a `DFOp ≈` equivalence) plus `consOp_equiv_of_DFOp_equiv` and the `runPipeline_append` rewrite — outline `Lemma/Pipeline.lean` and combine these to lift each per-op `DFOp ≈` into the `pre +++ ... +++ post` Pipeline equality yourself. Submit the whole file with submit_proof.
"""

_TEMPLATE_BUNDLE_ADDENDUM = """\
## Proof plan

You have access to one project meta-theorem file that packages the per-op lifts in *bundled* form: `LeanDBProof.PropertySkeleton.Bundle.HOE`. Open it with `lean_file_outline` to see the exact statements. It defines a structure `HoePair α β` with fields `lhs : Expr α β`, `rhs : Expr α β`, and `funcEq : lhs ≃ rhs` (the project's Expr-level semantic equivalence: same `runExpr` output on every input), and one `rewrite<Op>` *method* on `HoePair` per applicable op (the same op names listed below — e.g. `rewriteSelect` for `select`, `rewriteOrderBy` for `orderBy`); each method's result *is* the Pipeline-level corollary for that op.

The structure of your proof is therefore:

  (a) Define `<name>Lhs` and `<name>Rhs : Expr α β`.
  (b) Prove `<name>_funcEq : <name>Lhs ≃ <name>Rhs`.
  (c) Bundle them into one term `<name> : HoePair α β` (fields `lhs := <name>Lhs`, `rhs := <name>Rhs`, `funcEq := <name>_funcEq`).
  (d) Write one Pipeline-level corollary theorem per applicable op listed below, each with the matching `<name>.rewrite<Op>` method call as its one-line proof body, then submit_proof.
"""

_MODE_ADDENDA: dict[str, str] = {
    "baseline": "",
    "guide": _GUIDE_ADDENDUM,
    "template_bundle": _TEMPLATE_BUNDLE_ADDENDUM,
}


def _pair_bullet(pair: dict, catalog_dir: Path) -> str:
    """Format the pair (name + both PySpark expressions + signature +
    applicable ops) as a markdown bullet list appended to the base
    prose so the agent knows exactly what concrete pair to instantiate
    and which per-op corollaries to emit."""
    lhs, rhs = lookup_lib_entries(pair, catalog_dir)
    alpha, beta = _pair_shape(pair)
    ops = _applicable_ops(beta)
    return (
        "## This pair\n\n"
        f"- **name** = `{pair['name']}`\n"
        f"- **lhs_expr** (PySpark) = `{lhs['code']}`\n"
        f"- **rhs_expr** (PySpark) = `{rhs['code']}`\n"
        f"- **Expr shape** = `Expr ({alpha}) ({beta})`\n"
        f"- **Applicable ops** ({len(ops)}): "
        + ", ".join(f"`{op}`" for op in ops)
        + "\n"
    )


def task_prompt(
    pair: dict,
    mode: str,
    *,
    catalog_dir: Path,
    include_soundness_guard: bool = True,
) -> str:
    """Compose the full task prompt for one (pair, mode) trial.
    `mode` must be one of "baseline", "guide", "template_bundle".
    `catalog_dir` is the directory containing pair.json +
    lhs_expr.json + rhs_expr.json the pair's `name` indexes into.
    `include_soundness_guard` is accepted for signature parity with
    the other MPs (the shared runner passes it uniformly) but is a
    no-op here: HOE has no separate soundness guard. The "both sides
    `Expr`-only, authored independently" wording is the *definition*
    of the compared sides, not a guard, so it is always kept."""
    del include_soundness_guard
    if mode not in _MODE_ADDENDA:
        raise ValueError(
            f"unknown mode {mode!r} — expected one of {sorted(_MODE_ADDENDA)}"
        )
    sections = [
        _TASK_PROSE_HEAD.rstrip(),
        _pair_bullet(pair, catalog_dir).rstrip(),
    ]
    addendum = _MODE_ADDENDA[mode]
    if addendum:
        sections.append(addendum.rstrip())
    return "\n\n".join(sections) + "\n"
