import LeanDBProof.PropertySkeleton.Raw.UDF

namespace LeanDBProof.Corollary.Raw.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # UDF instance: `int_bitwise_and_two_cols` (Raw / loose-arg form)

  Catalog entry: `int_bitwise_and_two_cols` — the binary (two-column)
  counterpart to `int_bitwise_not`.

  - `builtin_call`: `col1.bitwiseAND(col2)`
  - `udf_lambda`: `lambda x, y: None if x is None or y is None
    else x & y` — under the universal Option lift this is exactly
    `Int.land` applied to the paired cells.

  Shape: `Expr (Int × Int) Int` (product carrier). Applicable ops: 6
  (`withColumnUpdate` / `withColumnAdd` / `select` / `orderBy` /
  `groupBy` / `dropDuplicates`); `filter` is N/A since the output is
  `Int`, not `Bool`.

  This is the Raw companion to
  `Corollary/Bundle/UDF/IntBitwiseAndTwoCols.lean`. The builtin side
  uses the genuine `Expr.bitwiseAnd` primitive (not a UDF wrapper),
  reading the product's components via `Expr.fst` / `Expr.snd`, so the
  `f_udf ≡ f_builtin` statement is faithful to P2. -/

/-- Column-level builtin Expr: `bitwiseAND` over the two paired cells. -/
def bitwiseAndBuiltin : Expr (Int × Int) Int :=
  Expr.bitwiseAnd Expr.fst Expr.snd

/-- Column-level UDF Expr wrapping `fun (x, y) => x & y`. -/
def bitwiseAndUdf : Expr (Int × Int) Int :=
  Expr.udf "int_bitwise_and_two_cols"
    (fun p : Int × Int => some (Int.land p.1 p.2))

/-- Column-level equivalence: both `runExpr`s reduce to
    `some (Int.land p.1 p.2)`. -/
theorem bitwiseAnd_funcEq : bitwiseAndUdf ≃ bitwiseAndBuiltin :=
  fun _ => rfl

/-- In-place column update; the result is written into the existing
    column `target_name` (which may be one of the inputs). -/
theorem udf_int_bitwise_and_two_cols_updateCol
    {RowSchema : Schema} {PreInput PostOutput : Type} {TargetType : Type}
    (target_name in_name1 in_name2 : ColName)
    [finder : FindCol RowSchema target_name TargetType]
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof Int)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndBuiltin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndUdf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnUpdate2_of_funcEq target_name in_name1 in_name2
    bitwiseAnd_funcEq pre post input

/-- Append-new-column `out_name := bitwiseAND(in_name1, in_name2)`. -/
theorem udf_int_bitwise_and_two_cols_appendCol
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, Int⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndBuiltin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndUdf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnAdd2_of_funcEq in_name1 in_name2 out_name
    bitwiseAnd_funcEq pre post input

/-- Select `bitwiseAND(in_name1, in_name2)` as new column `out_name`
    (Int); existing columns are dropped. -/
theorem udf_int_bitwise_and_two_cols_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, Int⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndBuiltin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndUdf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_select2_of_funcEq in_name1 in_name2 out_name
    bitwiseAnd_funcEq pre post input

/-- Sort rows by `bitwiseAND(in_name1, in_name2)`. -/
theorem udf_int_bitwise_and_two_cols_sortBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndBuiltin) ascending]) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndUdf) ascending]) Pipeline.nil +++ post) input :=
  UDF_rewrite_orderBy2_of_funcEq in_name1 in_name2 bitwiseAnd_funcEq
    ascending pre post input

/-- Group rows by `bitwiseAND(in_name1, in_name2)`. -/
theorem udf_int_bitwise_and_two_cols_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [DecidableEq (Row [⟨out_name, Int⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, Int⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndBuiltin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndUdf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_groupBy2_of_funcEq in_name1 in_name2 out_name
    bitwiseAnd_funcEq pre post input

/-- Keep first representative per distinct
    `bitwiseAND(in_name1, in_name2)`. -/
theorem udf_int_bitwise_and_two_cols_distinctOn
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [DecidableEq (Row [⟨key_name, Int⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndBuiltin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1) (Expr.byName in_name2))
          bitwiseAndUdf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_dropDuplicates2_of_funcEq in_name1 in_name2 key_name
    bitwiseAnd_funcEq pre post input

end LeanDBProof.Corollary.Raw.UDF
