"""Task-prompt assembly for UDF proof_agent runs.

Three modes share the same base prose; each appends a mode-specific
addendum:

  - baseline        : no addendum.
  - guide           : 3-step structural hint (instantiate -> funcEq ->
                      per-op lift) without naming the project
                      meta-theorem helpers.
  - template_bundle : 3-step plan naming the bundled presentation — the
                      `UdfPair` struct and its `rewrite<Op>` dot-notation
                      methods in `LeanDBProof.PropertySkeleton.Bundle.UDF`.

The base prose tells the agent the required artifact shape (Builtin /
Udf definitions + `funcEq` + one Pipeline-level corollary per
applicable op) and explicitly enumerates the applicable ops for this
trial's `(α, β)` Expr shape, so the agent does not have to discover
the helper-applicability rule itself."""

from __future__ import annotations

from pathlib import Path

from .catalog import lookup_lib_entries

_LEAN_OF_SPARK: dict[str, str] = {
    "double": "Float",
    "float": "Float32",
    "int": "Int",
    "long": "Int",
    "string": "String",
    "boolean": "Bool",
    "bool": "Bool",
    "date": "Std.Time.PlainDate",
}


def _lean_type(spark_type: str) -> str:
    """Map a PySpark dtype string from the UDF catalog to the matching
    `LeanDBProof.Basic.Expr` type name."""
    if spark_type not in _LEAN_OF_SPARK:
        raise ValueError(
            f"unsupported PySpark dtype {spark_type!r} — extend "
            f"_LEAN_OF_SPARK in udf/_shared/prompts.py"
        )
    return _LEAN_OF_SPARK[spark_type]


def _pair_shape(pair: dict) -> tuple[str, str]:
    """Return `(α, β)` Lean type names for the pair's single-arg
    `Expr α β`. `col_types[0]` becomes α; β is `Bool` when `is_bool` is
    True, otherwise `output_type` (when non-empty) or α (when empty)."""
    alpha = _lean_type(pair["col_types"][0])
    if pair.get("is_bool"):
        beta = "Bool"
    elif pair.get("output_type"):
        beta = _lean_type(pair["output_type"])
    else:
        beta = alpha
    return alpha, beta


_OP_ORDER = (
    "withColumnUpdate",
    "filter",
    "withColumnAdd",
    "select",
    "orderBy",
    "groupBy",
    "dropDuplicates",
)


def _applicable_ops(alpha: str, beta: str) -> list[str]:
    """Return the per-op helper list applicable to an `Expr α β` slot,
    matching the dispatch table in
    `LeanDBProof/PropertySkeleton/Raw/UDF.lean`:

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

You are given a (UDF, builtin) pair below. Produce a complete Lean 4 source file that proves: under any surrounding `pre +++ ... +++ post` Pipeline context, swapping the UDF column expression for the builtin column expression at a single DataFrame operator preserves the Pipeline's end-to-end result.

**Framework primitives** — all of these live in `LeanDBProof.Basic` (outline `Basic.lean` once to see all signatures):

  - `inductive Expr (α β : Type)` with `noncomputable def runExpr : Expr α β → α → Option β`. The full constructor list for the builtin side is here.
  - `inductive DFOp (InputKind OutputKind : DataKind)`. The op names in "Applicable ops" below are constructors of `DFOp`.
  - `inductive Pipeline (In Out : Type)` with `Pipeline.nil`, `Pipeline.consOp`, the infix `+++` (`Pipeline.append`), and `noncomputable def runPipeline : Pipeline In Out → In → Out`.

You must define, in the file:

  1. `<name>Builtin : Expr α β`  — the builtin column expression, built **only** from `LeanDBProof.Basic.Expr` constructors (outline `Basic.lean` for the full list). Do **not** wrap a Lean function with `Expr.udf` here — that hides the operation from the framework. Accept each primitive's null / identity / domain convention as-is.
  2. `<name>Udf : Expr α β`  — the UDF column expression. This is the only place `Expr.udf "<name>" f` is allowed: `f : α → β` is a plain Lean function whose body reflects the catalog's `udf_lambda` semantics (its explicit `None → ...` branch becomes `Option`-aware Lean control flow when applicable). The function `f` itself must NOT reference `Basic.Expr` or `runExpr` — it is a pure Lean term composed of Lean core / Mathlib primitives (e.g. `Float.isNaN`, `String.length`, `Option.bind`, arithmetic / Boolean operators, pattern matching). **Derive `f` ONLY from the Python `udf_lambda`'s described behaviour — transcribe what that lambda computes, directly from its own spec. Do NOT read off, reuse, or hand-re-implement the definition or internal computation of `<name>Builtin` (nor any builtin `Expr` constructor's `runExpr` reduction) when writing `f`.** The builtin and the UDF must be authored independently — from the PySpark side and the Python side respectively — so that `funcEq` proves a genuine coincidence of two separately-specified definitions, not a tautology. If `f` ends up mirroring the builtin's internal computation (so that `funcEq` is true only because you copied the builtin into the UDF), that is a soundness failure even when the file elaborates.
  3. **One Pipeline-level corollary per applicable op** (the list is given in the "Applicable ops" line below; depending on the pair's `(α, β)` shape there will be 6 or 7 of them). Each corollary states the `runPipeline` equality between two pipelines that differ at exactly one DFOp constructor — the builtin slot vs. the UDF slot — under arbitrary surrounding prefix and postfix pipelines.

The pair, its `(α, β)` shape, and the exact applicable-op list for this trial are spelled out below.

Submit the complete source with submit_proof once it elaborates.
"""


_GUIDE_ADDENDUM = """\
## Proof structure

The proof proceeds in three stages.

  Step 1 — Instantiate.
    Define `<name>Builtin` and `<name>Udf : Expr α β`.

  Step 2 — Column-level equivalence.
    Prove `<name>_funcEq : <name>Udf ≃ <name>Builtin` (`Expr.equiv`: semantic equivalence — same `runExpr` output on every input).

  Step 3 — Lift to Pipeline context, one op at a time.
    For each applicable op listed below, prove the `runPipeline`-equality between the two pipelines differing only at that DFOp slot. The `Lemma/Pipeline.lean` layer ships a `DFOp_<op>_equiv_of_funext` congruence lemma per op constructor (turning a pointwise column equality into a `DFOp ≈` equivalence) plus `consOp_equiv_of_DFOp_equiv` and the `runPipeline_append` rewrite — outline `Lemma/Pipeline.lean` and combine these to lift each per-op `DFOp ≈` into the `pre +++ ... +++ post` Pipeline equality yourself. Submit the whole file with submit_proof.
"""

_TEMPLATE_BUNDLE_ADDENDUM = """\
## Proof plan

You have access to one project meta-theorem file that packages the per-op lifts in *bundled* form: `LeanDBProof.PropertySkeleton.Bundle.UDF`. Open it with `lean_file_outline` to see the exact statements. It defines a structure `UdfPair α β` with fields `builtin : Expr α β`, `udf : Expr α β`, and `funcEq : udf ≃ builtin` (the project's Expr-level semantic equivalence: same `runExpr` output on every input), and one `rewrite<Op>` *method* on `UdfPair` per applicable op (the same op names listed below — e.g. `rewriteSelect` for `select`, `rewriteOrderBy` for `orderBy`); each method's result *is* the Pipeline-level corollary for that op.

The structure of your proof is therefore:

  (a) Define `<name>Builtin` and `<name>Udf : Expr α β`.
  (b) Prove `<name>_funcEq : <name>Udf ≃ <name>Builtin`.
  (c) Bundle them into one term `<name> : UdfPair α β` (fields `builtin := <name>Builtin`, `udf := <name>Udf`, `funcEq := <name>_funcEq`).
  (d) Write one Pipeline-level corollary theorem per applicable op listed below, each with the matching `<name>.rewrite<Op>` method call as its one-line proof body, then submit_proof.
"""

_MODE_ADDENDA: dict[str, str] = {
    "baseline": "",
    "guide": _GUIDE_ADDENDUM,
    "template_bundle": _TEMPLATE_BUNDLE_ADDENDUM,
}


def _pair_bullet(pair: dict, catalog_dir: Path) -> str:
    """Format the pair (names + code + signature + applicable ops) as a
    markdown bullet list appended to the base prose so the agent knows
    exactly what concrete pair to instantiate and which per-op
    corollaries to emit."""
    builtin, udf = lookup_lib_entries(pair, catalog_dir)
    alpha, beta = _pair_shape(pair)
    ops = _applicable_ops(alpha, beta)
    shape_desc = (
        f"α = β = `{alpha}`" if alpha == beta else f"α = `{alpha}`, β = `{beta}`"
    )
    return (
        "## This pair\n\n"
        f"- **name** = `{pair['name']}`\n"
        f"- **builtin_call** (PySpark) = `{builtin['code']}`\n"
        f"- **udf_lambda** (Python) = `{udf['code']}`\n"
        f"- **Expr shape** = `Expr {alpha} {beta}` ({shape_desc})\n"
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
    `mode` must be one of "baseline", "guide",
    "template_bundle".
    `catalog_dir` is the directory containing pairs_lean.json +
    builtin_call.json + udf_lambda.json the pair's `name` indexes
    into.
    `include_soundness_guard` is accepted for signature parity with the
    other MPs (the shared runner passes it uniformly) but is a no-op
    here: UDF has no separate soundness guard. The "builtin = `Expr`
    without `Expr.udf`" / "udf = `Expr.udf`" wording is the *definition*
    of the two compared sides, not a guard, so it is always kept."""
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
