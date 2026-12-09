import LeanDBProof.PropertySkeleton.Bundle.HOE

namespace LeanDBProof

open PropertySkeleton.Bundle

noncomputable def array_contains_zero_reverse_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      (Expr.compose Expr.id Expr.reverse)
      (Expr.lit (some (0 : Int))))
    (Expr.lit false)

noncomputable def array_contains_zero_reverse_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      Expr.id
      (Expr.lit (some (0 : Int))))
    (Expr.lit false)

theorem array_contains_zero_reverse_invariant_funcEq :
    array_contains_zero_reverse_invariantLhs ≃
      array_contains_zero_reverse_invariantRhs := by
  intro input
  simp [array_contains_zero_reverse_invariantLhs,
    array_contains_zero_reverse_invariantRhs, runExpr]

noncomputable def array_contains_zero_reverse_invariant :
    HoePair (List (Option Int)) Bool where
  lhs := array_contains_zero_reverse_invariantLhs
  rhs := array_contains_zero_reverse_invariantRhs
  funcEq := array_contains_zero_reverse_invariant_funcEq

theorem array_contains_zero_reverse_invariant_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt
          (FindCol.proof (ColType := List (Option Int))) Bool)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_contains_zero_reverse_invariantLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_contains_zero_reverse_invariantRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_reverse_invariant.rewriteWithColumnUpdate
    col_name pre post input

theorem array_contains_zero_reverse_invariant_filter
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
              array_contains_zero_reverse_invariantLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              array_contains_zero_reverse_invariantRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_reverse_invariant.rewriteFilter in_name pre post input

theorem array_contains_zero_reverse_invariant_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              array_contains_zero_reverse_invariantLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              array_contains_zero_reverse_invariantRhs))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_reverse_invariant.rewriteWithColumnAdd
    in_name out_name pre post input

theorem array_contains_zero_reverse_invariant_select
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
                array_contains_zero_reverse_invariantLhs)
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
                array_contains_zero_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_reverse_invariant.rewriteSelect
    in_name out_name pre post input

theorem array_contains_zero_reverse_invariant_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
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
                array_contains_zero_reverse_invariantLhs)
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
                array_contains_zero_reverse_invariantRhs)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_reverse_invariant.rewriteOrderBy
    in_name ascending pre post input

theorem array_contains_zero_reverse_invariant_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Bool }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_contains_zero_reverse_invariantLhs)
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
                array_contains_zero_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_reverse_invariant.rewriteGroupBy
    in_name out_name pre post input

theorem array_contains_zero_reverse_invariant_dropDuplicates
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
                array_contains_zero_reverse_invariantLhs)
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
                array_contains_zero_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact array_contains_zero_reverse_invariant.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
