import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

abbrev ArrOptInt := List (Option Int)

def exists_null_distinct_invariantLhs : Expr ArrOptInt Bool :=
  Expr.coalesce
    (Expr.exists Expr.id Expr.isNull)
    (Expr.lit False)

def exists_null_distinct_invariantRhs : Expr ArrOptInt Bool :=
  Expr.coalesce
    (Expr.exists (Expr.id.compose Expr.arrayDistinct) Expr.isNull)
    (Expr.lit False)

theorem exists_null_distinct_invariant_funcEq :
    exists_null_distinct_invariantLhs ≃
      exists_null_distinct_invariantRhs := by
  intro input
  simp [exists_null_distinct_invariantLhs,
    exists_null_distinct_invariantRhs, runExpr]
  letI : BEq (Option Int) := instBEqOfDecidableEq
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [List.any_eq_true] at h ⊢
    rcases h with ⟨x, hx, hp⟩
    exact ⟨x, List.mem_eraseDups.mpr hx, hp⟩
  · intro h
    rw [List.any_eq_true] at h ⊢
    rcases h with ⟨x, hx, hp⟩
    exact ⟨x, List.mem_eraseDups.mp hx, hp⟩

def exists_null_distinct_invariant : HoePair ArrOptInt Bool where
  lhs := exists_null_distinct_invariantLhs
  rhs := exists_null_distinct_invariantRhs
  funcEq := exists_null_distinct_invariant_funcEq

theorem exists_null_distinct_invariant_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name ArrOptInt]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof) Bool)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose exists_null_distinct_invariantLhs))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose exists_null_distinct_invariantRhs))
        Pipeline.nil +++ post)
      input := by
  exact exists_null_distinct_invariant.rewriteWithColumnUpdate
    col_name pre post input

theorem exists_null_distinct_invariant_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name ArrOptInt]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.filter
          ((Expr.byName in_name).compose exists_null_distinct_invariantLhs))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.filter
          ((Expr.byName in_name).compose exists_null_distinct_invariantRhs))
        Pipeline.nil +++ post)
      input := by
  exact exists_null_distinct_invariant.rewriteFilter in_name pre post input

theorem exists_null_distinct_invariant_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name ArrOptInt]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose exists_null_distinct_invariantLhs))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose exists_null_distinct_invariantRhs))
        Pipeline.nil +++ post)
      input := by
  exact exists_null_distinct_invariant.rewriteWithColumnAdd
    in_name out_name pre post input

theorem exists_null_distinct_invariant_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name ArrOptInt]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Bool }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose exists_null_distinct_invariantLhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose exists_null_distinct_invariantRhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact exists_null_distinct_invariant.rewriteSelect
    in_name out_name pre post input

theorem exists_null_distinct_invariant_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name ArrOptInt]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose exists_null_distinct_invariantLhs)
            ascending])
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose exists_null_distinct_invariantRhs)
            ascending])
        Pipeline.nil +++ post)
      input := by
  exact exists_null_distinct_invariant.rewriteOrderBy
    in_name ascending pre post input

theorem exists_null_distinct_invariant_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name ArrOptInt]
    [DecidableEq (Row [{ name := out_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Bool }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose exists_null_distinct_invariantLhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose exists_null_distinct_invariantRhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact exists_null_distinct_invariant.rewriteGroupBy
    in_name out_name pre post input

theorem exists_null_distinct_invariant_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name ArrOptInt]
    [DecidableEq (Row [{ name := key_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose exists_null_distinct_invariantLhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose exists_null_distinct_invariantRhs)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact exists_null_distinct_invariant.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
