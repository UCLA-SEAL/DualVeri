import LeanDBProof.PropertySkeleton.Raw.UDF

namespace LeanDBProof.Corollary.Raw.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # UDF instance: `int_least_three_cols` (Raw / loose-arg form)

  Synthetic *strict* three-column demonstrator for the ternary UDF
  skeleton — the null-propagating 3-arg analogue of
  `int_least_two_cols`.

  - `builtin_call`: `least(col1, col2, col3)` (strict: any null input
    yields null)
  - `udf_lambda`: `lambda x, y, z: min(x, y, z)` under the strict
    Option lift.

  Shape: `Expr (Int × Int × Int) Int` (right-associated product
  carrier). Applicable ops: 6 (`withColumnUpdate` / `withColumnAdd` /
  `select` / `orderBy` / `groupBy` / `dropDuplicates`); `filter` is
  N/A (output is `Int`).

  NOTE — not a verbatim catalog entry. The catalog's actual
  three-column least (`double_least_na_n_aware_three_cols`) is
  NaN-aware and inspects per-argument nullness, which the strict
  product carrier cannot model; faithfully covering it is deferred to
  an option-preserving carrier. This file exercises the ternary
  helpers on the strict fragment they do cover. -/

/-- Column-level builtin Expr: strict 3-way `least`, reading the
    product's components via `Expr.fst` / `Expr.snd` and the genuine
    `Expr.least` primitive. -/
def leastBuiltin : Expr (Int × Int × Int) Int :=
  Expr.least (Expr.least Expr.fst (Expr.compose Expr.snd Expr.fst))
    (Expr.compose Expr.snd Expr.snd)

/-- Column-level UDF Expr wrapping `fun (x, y, z) => min (min x y) z`. -/
def leastUdf : Expr (Int × Int × Int) Int :=
  Expr.udf "int_least_three_cols"
    (fun p : Int × Int × Int => some (min (min p.1 p.2.1) p.2.2))

/-- Column-level equivalence: both `runExpr`s reduce to
    `some (min (min p.1 p.2.1) p.2.2)`. -/
theorem least_funcEq : leastUdf ≃ leastBuiltin :=
  fun _ => rfl

/-- In-place column update; result written into `target_name`. -/
theorem udf_int_least_three_cols_updateCol
    {RowSchema : Schema} {PreInput PostOutput : Type} {TargetType : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [finder : FindCol RowSchema target_name TargetType]
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (Schema.replaceAt finder.proof Int)).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastBuiltin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastUdf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnUpdate3_of_funcEq target_name in_name1 in_name2
    in_name3 least_funcEq pre post input

/-- Append-new-column `out_name := least(in_name1, in_name2, in_name3)`. -/
theorem udf_int_least_three_cols_appendCol
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat (RowSchema ⊕ [⟨out_name, Int⟩])).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastBuiltin)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastUdf)) Pipeline.nil +++ post) input :=
  UDF_rewrite_withColumnAdd3_of_funcEq in_name1 in_name2 in_name3 out_name
    least_funcEq pre post input

/-- Select `least(in_name1, in_name2, in_name3)` as new column
    `out_name` (Int); existing columns are dropped. -/
theorem udf_int_least_three_cols_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.flat [⟨out_name, Int⟩]).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastBuiltin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastUdf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_select3_of_funcEq in_name1 in_name2 in_name3 out_name
    least_funcEq pre post input

/-- Sort rows by `least(in_name1, in_name2, in_name3)`. -/
theorem udf_int_least_three_cols_sortBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastBuiltin) ascending]) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastUdf) ascending]) Pipeline.nil +++ post) input :=
  UDF_rewrite_orderBy3_of_funcEq in_name1 in_name2 in_name3 least_funcEq
    ascending pre post input

/-- Group rows by `least(in_name1, in_name2, in_name3)`. -/
theorem udf_int_least_three_cols_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [⟨out_name, Int⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
              (DataKind.grouped [⟨out_name, Int⟩] RowSchema).toType
              PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastBuiltin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastUdf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_groupBy3_of_funcEq in_name1 in_name2 in_name3 out_name
    least_funcEq pre post input

/-- Keep first representative per distinct
    `least(in_name1, in_name2, in_name3)`. -/
theorem udf_int_least_three_cols_distinctOn
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [⟨key_name, Int⟩])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastBuiltin) Expr.nilRow)) Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name (Expr.compose
          (Expr.pair (Expr.byName in_name1)
            (Expr.pair (Expr.byName in_name2) (Expr.byName in_name3)))
          leastUdf) Expr.nilRow)) Pipeline.nil +++ post) input :=
  UDF_rewrite_dropDuplicates3_of_funcEq in_name1 in_name2 in_name3 key_name
    least_funcEq pre post input

end LeanDBProof.Corollary.Raw.UDF
