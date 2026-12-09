import LeanDBProof.PropertySkeleton.Bundle.UDF
import Mathlib

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace IntMedian3

abbrev Triple := Int × Int × Int

lemma int_compare_lt_or_eq_iff_le (x y : Int) :
    (compare x y = Ordering.lt ∨ x = y) ↔ x ≤ y := by
  rw [Int.compare_eq_ite_le]
  by_cases hxy : x ≤ y
  · by_cases hyx : y ≤ x
    · simp [hxy, hyx]
      omega
    · simp [hxy, hyx]
  · by_cases hyx : y ≤ x
    · simp [hxy, hyx]
      omega
    · simp [hxy, hyx]
      omega

noncomputable def xExpr : Expr Triple Int := Expr.fst

noncomputable def yzExpr : Expr Triple (Int × Int) := Expr.snd

noncomputable def yExpr : Expr Triple Int := yzExpr.compose Expr.fst

noncomputable def zExpr : Expr Triple Int := yzExpr.compose Expr.snd

noncomputable def xBetween : Expr Triple Bool :=
  Expr.or (Expr.and (Expr.le yExpr xExpr) (Expr.le xExpr zExpr))
    (Expr.and (Expr.le zExpr xExpr) (Expr.le xExpr yExpr))

noncomputable def yBetween : Expr Triple Bool :=
  Expr.or (Expr.and (Expr.le xExpr yExpr) (Expr.le yExpr zExpr))
    (Expr.and (Expr.le zExpr yExpr) (Expr.le yExpr xExpr))

noncomputable def int_median3_by_array_sort_comparison_networkBuiltin :
    Expr Triple Int :=
  Expr.when xBetween xExpr (Expr.when yBetween yExpr zExpr)

noncomputable def int_median3_by_array_sort_comparison_networkUdf :
    Expr Triple Int :=
  Expr.udf "int_median3_by_array_sort_comparison_network" fun p =>
    let x := p.1
    let y := p.2.1
    let z := p.2.2
    if ((y <= x && x <= z) || (z <= x && x <= y)) then
      some x
    else if ((x <= y && y <= z) || (z <= y && y <= x)) then
      some y
    else
      some z

theorem int_median3_by_array_sort_comparison_network_funcEq :
    ∀ p,
      runExpr int_median3_by_array_sort_comparison_networkUdf p =
        runExpr int_median3_by_array_sort_comparison_networkBuiltin p := by
  rintro ⟨x, y, z⟩
  simp [int_median3_by_array_sort_comparison_networkUdf,
    int_median3_by_array_sort_comparison_networkBuiltin, xBetween,
    yBetween, xExpr, yExpr, yzExpr, zExpr, runExpr,
    int_compare_lt_or_eq_iff_le]

noncomputable def int_median3_by_array_sort_comparison_network :
    UdfPair3 Int Int Int Int where
  builtin := int_median3_by_array_sort_comparison_networkBuiltin
  udf := int_median3_by_array_sort_comparison_networkUdf
  funcEq := int_median3_by_array_sort_comparison_network_funcEq

theorem int_median3_by_array_sort_comparison_network_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_median3_by_array_sort_comparison_networkBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_median3_by_array_sort_comparison_networkUdf))
          Pipeline.nil +++ post)
      input := by
  exact int_median3_by_array_sort_comparison_network.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem int_median3_by_array_sort_comparison_network_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_median3_by_array_sort_comparison_networkBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_median3_by_array_sort_comparison_networkUdf))
          Pipeline.nil +++ post)
      input := by
  exact int_median3_by_array_sort_comparison_network.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_median3_by_array_sort_comparison_network_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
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
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact int_median3_by_array_sort_comparison_network.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_median3_by_array_sort_comparison_network_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkUdf)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact int_median3_by_array_sort_comparison_network.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem int_median3_by_array_sort_comparison_network_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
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
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact int_median3_by_array_sort_comparison_network.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_median3_by_array_sort_comparison_network_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_median3_by_array_sort_comparison_networkUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact int_median3_by_array_sort_comparison_network.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input

end IntMedian3
