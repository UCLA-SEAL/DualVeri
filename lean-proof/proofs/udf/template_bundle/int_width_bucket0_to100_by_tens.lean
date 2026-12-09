import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF
import Mathlib

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_width_bucket0_to100_by_tensBuiltin : Expr Int Int :=
  Expr.widthBucket Expr.cast (Expr.lit (0 : Rat)) (Expr.lit (100 : Rat))
    (Expr.lit (10 : Int))

noncomputable def int_width_bucket0_to100_by_tensUdf : Expr Int Int :=
  Expr.udf "int_width_bucket0_to100_by_tens" fun x =>
    some (if x < 0 then 0 else if x >= 100 then 11 else x / 10 + 1)

theorem int_width_bucket0_to100_by_tens_funcEq :
    ∀ x, runExpr int_width_bucket0_to100_by_tensUdf x =
      runExpr int_width_bucket0_to100_by_tensBuiltin x := by
  intro x
  unfold int_width_bucket0_to100_by_tensUdf
    int_width_bucket0_to100_by_tensBuiltin
  simp [runExpr]
  by_cases hx0 : x < 0
  · have hx0q : (x : Rat) < 0 := by exact_mod_cast hx0
    simp [hx0, hx0q, Castable.cast]
  · by_cases hx100 : 100 ≤ x
    · have hx0q : ¬ (x : Rat) < 0 := by exact_mod_cast hx0
      have hx100q : 100 ≤ (x : Rat) := by exact_mod_cast hx100
      simp [hx0, hx100, hx0q, hx100q, Castable.cast]
    · have hx0q : ¬ (x : Rat) < 0 := by exact_mod_cast hx0
      have hx100q : ¬ 100 ≤ (x : Rat) := by exact_mod_cast hx100
      have hfloor :
          ((10 * (x : Rat) / 100).floor + 1 : Int) = x / 10 + 1 := by
        interval_cases x <;> norm_num [Rat.floor_def]
      simp [hx0, hx100, hx0q, hx100q, Castable.cast, hfloor]

noncomputable def int_width_bucket0_to100_by_tens : UdfPair Int Int where
  builtin := int_width_bucket0_to100_by_tensBuiltin
  udf := int_width_bucket0_to100_by_tensUdf
  funcEq := int_width_bucket0_to100_by_tens_funcEq

theorem int_width_bucket0_to100_by_tens_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            int_width_bucket0_to100_by_tensBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose int_width_bucket0_to100_by_tensUdf))
        Pipeline.nil +++ post)
      input := by
  exact int_width_bucket0_to100_by_tens.rewriteWithColumnUpdate col_name pre
    post input

theorem int_width_bucket0_to100_by_tens_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            int_width_bucket0_to100_by_tensBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose int_width_bucket0_to100_by_tensUdf))
        Pipeline.nil +++ post)
      input := by
  exact int_width_bucket0_to100_by_tens.rewriteWithColumnAdd in_name out_name
    pre post input

theorem int_width_bucket0_to100_by_tens_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat
      [{ name := out_name, type := Int }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              int_width_bucket0_to100_by_tensBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose int_width_bucket0_to100_by_tensUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact int_width_bucket0_to100_by_tens.rewriteSelect in_name out_name pre
    post input

theorem int_width_bucket0_to100_by_tens_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose
              int_width_bucket0_to100_by_tensBuiltin)
            ascending])
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose int_width_bucket0_to100_by_tensUdf)
            ascending])
        Pipeline.nil +++ post)
      input := by
  exact int_width_bucket0_to100_by_tens.rewriteOrderBy in_name ascending pre
    post input

theorem int_width_bucket0_to100_by_tens_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              int_width_bucket0_to100_by_tensBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose int_width_bucket0_to100_by_tensUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact int_width_bucket0_to100_by_tens.rewriteGroupBy in_name out_name pre
    post input

theorem int_width_bucket0_to100_by_tens_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose
              int_width_bucket0_to100_by_tensBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose int_width_bucket0_to100_by_tensUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact int_width_bucket0_to100_by_tens.rewriteDropDuplicates in_name key_name
    pre post input
