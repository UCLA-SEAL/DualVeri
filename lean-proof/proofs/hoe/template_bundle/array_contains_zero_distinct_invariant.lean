import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

private theorem mem_eraseDups_option_int {a : Option Int}
    {xs : List (Option Int)} :
    a ∈ @List.eraseDups (Option Int) (instBEqOfDecidableEq) xs ↔ a ∈ xs := by
  exact @List.mem_eraseDups (Option Int) (instBEqOfDecidableEq)
    (inferInstance) a xs

def array_contains_zero_distinct_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      ((Expr.id : Expr (List (Option Int)) (List (Option Int))).compose
        (Expr.arrayDistinct (α := Option Int)))
      (Expr.lit (some (0 : Int))))
    (Expr.lit false)

def array_contains_zero_distinct_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      (Expr.id : Expr (List (Option Int)) (List (Option Int)))
      (Expr.lit (some (0 : Int))))
    (Expr.lit false)

theorem array_contains_zero_distinct_invariant_funcEq :
    array_contains_zero_distinct_invariantLhs ≃
      array_contains_zero_distinct_invariantRhs := by
  intro x
  simp [array_contains_zero_distinct_invariantLhs,
    array_contains_zero_distinct_invariantRhs, runExpr]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [List.any_eq_true] at h ⊢
    rcases h with ⟨a, ha, hp⟩
    exact ⟨a, (mem_eraseDups_option_int.mp ha), hp⟩
  · intro h
    rw [List.any_eq_true] at h ⊢
    rcases h with ⟨a, ha, hp⟩
    exact ⟨a, (mem_eraseDups_option_int.mpr ha), hp⟩

def array_contains_zero_distinct_invariant :
    HoePair (List (Option Int)) Bool where
  lhs := array_contains_zero_distinct_invariantLhs
  rhs := array_contains_zero_distinct_invariantRhs
  funcEq := array_contains_zero_distinct_invariant_funcEq

theorem array_contains_zero_distinct_invariant_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Bool)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_contains_zero_distinct_invariantLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_contains_zero_distinct_invariantRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_distinct_invariant.rewriteWithColumnUpdate
    col_name pre post input

theorem array_contains_zero_distinct_invariant_filter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              array_contains_zero_distinct_invariantLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              array_contains_zero_distinct_invariantRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_distinct_invariant.rewriteFilter
    in_name pre post input

theorem array_contains_zero_distinct_invariant_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              array_contains_zero_distinct_invariantLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              array_contains_zero_distinct_invariantRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_distinct_invariant.rewriteWithColumnAdd
    in_name out_name pre post input

theorem array_contains_zero_distinct_invariant_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Bool }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_contains_zero_distinct_invariantLhs)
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
                array_contains_zero_distinct_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_distinct_invariant.rewriteSelect
    in_name out_name pre post input

theorem array_contains_zero_distinct_invariant_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [Ord Bool]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                array_contains_zero_distinct_invariantLhs)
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
                array_contains_zero_distinct_invariantRhs)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_distinct_invariant.rewriteOrderBy
    in_name ascending pre post input

theorem array_contains_zero_distinct_invariant_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped
        [{ name := out_name, type := Bool }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_contains_zero_distinct_invariantLhs)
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
                array_contains_zero_distinct_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_distinct_invariant.rewriteGroupBy
    in_name out_name pre post input

theorem array_contains_zero_distinct_invariant_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                array_contains_zero_distinct_invariantLhs)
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
                array_contains_zero_distinct_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_distinct_invariant.rewriteDropDuplicates
    in_name key_name pre post input
