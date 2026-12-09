import LeanDBProof.PropertySkeleton.Raw.UDF

namespace LeanDBProof.Corollary.Raw.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # UDF instance: `int_nvl2_select_string_arms` (null-branching)

  Catalog entry: `int_nvl2_select_string_arms`.

  - `builtin_call`: `nvl2(x, y, z)` — `y` if `x` is non-null, else `z`.
  - `udf_lambda`: `lambda x, y, z: y if x is not None else z`.

  This is NOT a strict product-carrier lift: the UDF inspects whether
  `x` is null, so it cannot go through the `UdfPair*` skeleton (whose
  `Expr.pair` read binds nulls away). Instead both sides are modelled
  directly on a concrete schema:

  - builtin: `when (x is not null) y z`, where the condition reifies the
    `x` cell into an `Option Int` value (`consRow` + `fst`) and tests it
    with `isNotNull`.
  - UDF: the now-nullable `Expr.udf` lets the opaque body return the
    selected (possibly-null) arm directly.

  Both sides have type `Expr (Row Nvl2Schema) String`, the column-level
  equivalence closes by `rfl`, and it lifts to a pipeline-level rewrite
  via the generic op-pair theorem. -/

abbrev Nvl2Schema : Schema :=
  [⟨"x", Int⟩, ⟨"y", String⟩, ⟨"z", String⟩]

/-- Builtin `nvl2(x, y, z)` via `when (x is not null) y z`. -/
def nvl2Builtin : Expr (Row Nvl2Schema) String :=
  Expr.when
    (Expr.compose (Expr.consRow "x" (Expr.byName "x") Expr.nilRow)
      (Expr.compose Expr.fst Expr.isNotNull))
    (Expr.byName "y") (Expr.byName "z")

/-- UDF `fun x y z => y if x is not None else z`, reading the three
    cells off the row (each `Option`-typed) and returning the selected
    arm — null included — through the nullable `Expr.udf`. -/
def nvl2Udf : Expr (Row Nvl2Schema) String :=
  Expr.udf "int_nvl2_select_string_arms" (fun (r : Row Nvl2Schema) =>
    if r.1.isSome then r.2.1 else r.2.2.1)

/-- Column-level equivalence: both sides reduce to
    `if x.isSome then y else z`. -/
theorem nvl2_funcEq : nvl2Builtin ≃ nvl2Udf :=
  fun _ => rfl

/-- Append `nvl2(x, y, z)` as a new String column `out_name`. -/
theorem udf_int_nvl2_select_string_arms_appendCol
    {PreInput PostOutput : Type} (out_name : ColName)
    (pre : Pipeline PreInput (DataKind.flat Nvl2Schema).toType)
    (post : Pipeline
              (DataKind.flat (Nvl2Schema ⊕ [⟨out_name, String⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name nvl2Builtin)
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name nvl2Udf)
        Pipeline.nil +++ post) input :=
  UDF_rewrite_op_pair _ _
    (DFOp_withColumnAdd_equiv_of_funext out_name nvl2_funcEq)
    pre post input

end LeanDBProof.Corollary.Raw.UDF
