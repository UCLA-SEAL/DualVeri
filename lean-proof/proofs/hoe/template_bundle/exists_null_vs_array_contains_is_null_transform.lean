import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def exists_null_vs_array_contains_is_null_transformLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce (Expr.exists Expr.id Expr.isNull) (Expr.lit false)

noncomputable def exists_null_vs_array_contains_is_null_transformRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains (Expr.transform Expr.id Expr.isNull) (Expr.lit true))
    (Expr.lit false)

lemma exists_null_vs_array_contains_is_null_transform_any_eq
    (xs : List (Option Int)) :
    xs.any (fun x => x.isNone) =
      xs.any ((fun x => decide (x = some true)) ∘ fun x => some x.isNone) := by
  apply List.any_congr rfl
  intro a
  cases a <;> simp

theorem exists_null_vs_array_contains_is_null_transform_funcEq :
    exists_null_vs_array_contains_is_null_transformLhs ≃
      exists_null_vs_array_contains_is_null_transformRhs := by
  intro xs
  simp [exists_null_vs_array_contains_is_null_transformLhs,
    exists_null_vs_array_contains_is_null_transformRhs, runExpr,
    exists_null_vs_array_contains_is_null_transform_any_eq]

noncomputable def exists_null_vs_array_contains_is_null_transform :
    HoePair (List (Option Int)) Bool where
  lhs := exists_null_vs_array_contains_is_null_transformLhs
  rhs := exists_null_vs_array_contains_is_null_transformRhs
  funcEq := exists_null_vs_array_contains_is_null_transform_funcEq

theorem exists_null_vs_array_contains_is_null_transform_withColumnUpdate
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
              exists_null_vs_array_contains_is_null_transformLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              exists_null_vs_array_contains_is_null_transformRhs))
          Pipeline.nil +++
        post)
      input := by
  exact exists_null_vs_array_contains_is_null_transform.rewriteWithColumnUpdate
    col_name pre post input

theorem exists_null_vs_array_contains_is_null_transform_filter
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
              exists_null_vs_array_contains_is_null_transformLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              exists_null_vs_array_contains_is_null_transformRhs))
          Pipeline.nil +++
        post)
      input := by
  exact exists_null_vs_array_contains_is_null_transform.rewriteFilter
    in_name pre post input

theorem exists_null_vs_array_contains_is_null_transform_withColumnAdd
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
              exists_null_vs_array_contains_is_null_transformLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              exists_null_vs_array_contains_is_null_transformRhs))
          Pipeline.nil +++
        post)
      input := by
  exact exists_null_vs_array_contains_is_null_transform.rewriteWithColumnAdd
    in_name out_name pre post input

theorem exists_null_vs_array_contains_is_null_transform_select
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
                exists_null_vs_array_contains_is_null_transformLhs)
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
                exists_null_vs_array_contains_is_null_transformRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact exists_null_vs_array_contains_is_null_transform.rewriteSelect
    in_name out_name pre post input

theorem exists_null_vs_array_contains_is_null_transform_orderBy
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
                exists_null_vs_array_contains_is_null_transformLhs)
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
                exists_null_vs_array_contains_is_null_transformRhs)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact exists_null_vs_array_contains_is_null_transform.rewriteOrderBy
    in_name ascending pre post input

theorem exists_null_vs_array_contains_is_null_transform_groupBy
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
                exists_null_vs_array_contains_is_null_transformLhs)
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
                exists_null_vs_array_contains_is_null_transformRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact exists_null_vs_array_contains_is_null_transform.rewriteGroupBy
    in_name out_name pre post input

theorem exists_null_vs_array_contains_is_null_transform_dropDuplicates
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
                exists_null_vs_array_contains_is_null_transformLhs)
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
                exists_null_vs_array_contains_is_null_transformRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact exists_null_vs_array_contains_is_null_transform.rewriteDropDuplicates
    in_name key_name pre post input
