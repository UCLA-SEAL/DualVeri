import LeanDBProof.PropertySkeleton.Bundle.UDF
import Mathlib.Tactic

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_factorial_spark_null_rangeBuiltin : Expr Int Int :=
  Expr.when
    ((Expr.lt Expr.id (Expr.lit (0 : Int))).or
      (Expr.gt Expr.id (Expr.lit (20 : Int))))
    Expr.null
    Expr.factorial

def int_factorial_spark_null_rangeUdfFun (x : Int) : Option Int :=
  if x < 0 || x > 20 then
    none
  else
    match x with
    | 0 => some 1
    | 1 => some 1
    | 2 => some 2
    | 3 => some 6
    | 4 => some 24
    | 5 => some 120
    | 6 => some 720
    | 7 => some 5040
    | 8 => some 40320
    | 9 => some 362880
    | 10 => some 3628800
    | 11 => some 39916800
    | 12 => some 479001600
    | 13 => some 6227020800
    | 14 => some 87178291200
    | 15 => some 1307674368000
    | 16 => some 20922789888000
    | 17 => some 355687428096000
    | 18 => some 6402373705728000
    | 19 => some 121645100408832000
    | 20 => some 2432902008176640000
    | _ => none

noncomputable def int_factorial_spark_null_rangeUdf : Expr Int Int :=
  Expr.udf
    "int_factorial_spark_null_range"
    int_factorial_spark_null_rangeUdfFun

theorem int_factorial_spark_null_range_funcEq :
    ∀ x, runExpr int_factorial_spark_null_rangeUdf x =
      runExpr int_factorial_spark_null_rangeBuiltin x := by
  intro x
  unfold int_factorial_spark_null_rangeUdf
  unfold int_factorial_spark_null_rangeBuiltin
  unfold int_factorial_spark_null_rangeUdfFun
  by_cases hlt : x < 0
  · have hcmp : compare x 0 = Ordering.lt :=
      (compareOfLessAndEq_eq_lt).mpr hlt
    simp [runExpr, hlt, hcmp]
  · by_cases hgt : x > 20
    · have hcmp : compare x 20 = Ordering.gt := by
        exact (compareOfLessAndEq_eq_gt (@le_antisymm Int _) (le_total)
          (by intro a b; exact not_le) x 20).mpr hgt
      simp [runExpr, hlt, hgt, hcmp]
    · have hx0 : 0 ≤ x := by omega
      have hx20 : x ≤ 20 := by omega
      interval_cases x <;> decide

noncomputable def int_factorial_spark_null_range : UdfPair Int Int where
  builtin := int_factorial_spark_null_rangeBuiltin
  udf := int_factorial_spark_null_rangeUdf
  funcEq := int_factorial_spark_null_range_funcEq

theorem int_factorial_spark_null_range_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_factorial_spark_null_rangeBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_factorial_spark_null_rangeUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_factorial_spark_null_range.rewriteWithColumnUpdate
    col_name pre post input

theorem int_factorial_spark_null_range_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_factorial_spark_null_rangeBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_factorial_spark_null_rangeUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_factorial_spark_null_range.rewriteWithColumnAdd
    in_name out_name pre post input

theorem int_factorial_spark_null_range_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_factorial_spark_null_range.rewriteSelect
    in_name out_name pre post input

theorem int_factorial_spark_null_range_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name Int]
    [Ord Int] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact int_factorial_spark_null_range.rewriteOrderBy
    in_name ascending pre post input

theorem int_factorial_spark_null_range_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_factorial_spark_null_range.rewriteGroupBy
    in_name out_name pre post input

theorem int_factorial_spark_null_range_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name Int]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                int_factorial_spark_null_rangeUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_factorial_spark_null_range.rewriteDropDuplicates
    in_name key_name pre post input
