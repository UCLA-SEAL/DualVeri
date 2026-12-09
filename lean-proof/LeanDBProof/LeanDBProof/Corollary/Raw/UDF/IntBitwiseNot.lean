import LeanDBProof.PropertySkeleton.Raw.UDF

namespace LeanDBProof.Corollary.Raw.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # UDF instance: `int_bitwise_not` (Raw / loose-arg form)

  Catalog entry: `int_bitwise_not`.

  - `builtin_call`: `F.bitwiseNOT(col)`
  - `udf_lambda` (essentially): bitwise NOT, i.e. `~n = -n - 1`
    (two's-complement complement under arbitrary-precision `Int`).

  Shape: `Expr Int Int` (self-typed). Applicable ops: 6
  (`withColumnUpdate` / `withColumnAdd` / `select` / `orderBy` /
  `groupBy` / `dropDuplicates`).

  This file is the Raw companion to
  `Corollary/Bundle/UDF/IntBitwiseNot.lean`; it keeps the original
  per-DFOp `udf_*` wrappers so users wanting the loose-argument
  presentation can read it side-by-side with the bundled form. -/

/-- Column-level builtin Expr: `F.bitwiseNOT`. -/
def bitwiseNotBuiltin : Expr Int Int := Expr.bitwiseNot

/-- Column-level UDF Expr wrapping `fun n => -n - 1`. -/
def bitwiseNotUdf : Expr Int Int :=
  Expr.udf "int_bitwise_not" (fun n : Int => some (-n - 1))

/-- Column-level equivalence: both `runExpr`s reduce to `some (-n - 1)`. -/
theorem bitwiseNot_funcEq : bitwiseNotUdf ≃ bitwiseNotBuiltin :=
  fun _ => rfl

/-- In-place column update. -/
theorem udf_int_bitwise_not_updateCol
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [finder : FindCol RowSchema col_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof Int)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) bitwiseNotBuiltin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          (Expr.compose (Expr.byName col_name) bitwiseNotUdf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnUpdate_of_funcEq col_name bitwiseNot_funcEq
    pre post input

/-- Append-new-column. -/
theorem udf_int_bitwise_not_appendCol
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, Int⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) bitwiseNotBuiltin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (Expr.compose (Expr.byName in_name) bitwiseNotUdf))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnAdd_of_funcEq in_name out_name bitwiseNot_funcEq
    pre post input

/-- Select `bitwiseNot(in_name)` as new column `out_name` (Int);
    existing columns are dropped. -/
theorem udf_int_bitwise_not_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, Int⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) bitwiseNotBuiltin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) bitwiseNotUdf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_select_of_funcEq in_name out_name bitwiseNot_funcEq
    pre post input

/-- Sort rows by `bitwiseNot(in_name)`. -/
theorem udf_int_bitwise_not_sortBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) bitwiseNotBuiltin) ascending])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName in_name) bitwiseNotUdf) ascending])
        Pipeline.nil +++ post) input :=
  UDF_rewrite_orderBy_of_funcEq in_name bitwiseNot_funcEq ascending
    pre post input

/-- Group rows by `bitwiseNot(in_name)`. -/
theorem udf_int_bitwise_not_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [⟨out_name, Int⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, Int⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) bitwiseNotBuiltin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (Expr.compose (Expr.byName in_name) bitwiseNotUdf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_groupBy_of_funcEq in_name out_name bitwiseNot_funcEq
    pre post input

/-- Keep first representative per distinct `bitwiseNot(in_name)`. -/
theorem udf_int_bitwise_not_distinctOn
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [⟨key_name, Int⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) bitwiseNotBuiltin) Expr.nilRow))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (Expr.compose (Expr.byName in_name) bitwiseNotUdf) Expr.nilRow))
        Pipeline.nil +++ post) input :=
  UDF_rewrite_dropDuplicates_of_funcEq in_name key_name bitwiseNot_funcEq
    pre post input

end LeanDBProof.Corollary.Raw.UDF
