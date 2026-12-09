import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

abbrev ArrOptInt := List (Option Int)

noncomputable def forall_non_negative_nulls_as_true_vs_non_null_filterLhs :
    Expr ArrOptInt Bool :=
  Expr.forall Expr.id
    (Expr.or Expr.isNull (Expr.ge Expr.id (Expr.lit (some 0))))

noncomputable def forall_non_negative_nulls_as_true_vs_non_null_filterRhs :
    Expr ArrOptInt Bool :=
  Expr.forall (Expr.filter Expr.id Expr.isNotNull)
    (Expr.ge Expr.id (Expr.lit (some 0)))

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_funcEq :
    Expr.equiv
      forall_non_negative_nulls_as_true_vs_non_null_filterLhs
      forall_non_negative_nulls_as_true_vs_non_null_filterRhs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | none =>
          simp [forall_non_negative_nulls_as_true_vs_non_null_filterLhs,
            forall_non_negative_nulls_as_true_vs_non_null_filterRhs,
            runExpr] at ih ⊢
      | some i =>
          simp [forall_non_negative_nulls_as_true_vs_non_null_filterLhs,
            forall_non_negative_nulls_as_true_vs_non_null_filterRhs,
            runExpr] at ih ⊢

noncomputable def forall_non_negative_nulls_as_true_vs_non_null_filter :
    HoePair ArrOptInt Bool where
  lhs := forall_non_negative_nulls_as_true_vs_non_null_filterLhs
  rhs := forall_non_negative_nulls_as_true_vs_non_null_filterRhs
  funcEq := forall_non_negative_nulls_as_true_vs_non_null_filter_funcEq

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name ArrOptInt]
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
              forall_non_negative_nulls_as_true_vs_non_null_filterLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              forall_non_negative_nulls_as_true_vs_non_null_filterRhs))
          Pipeline.nil +++
        post)
      input := by
  exact forall_non_negative_nulls_as_true_vs_non_null_filter.rewriteWithColumnUpdate
    col_name pre post input

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name ArrOptInt]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              forall_non_negative_nulls_as_true_vs_non_null_filterLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              forall_non_negative_nulls_as_true_vs_non_null_filterRhs))
          Pipeline.nil +++
        post)
      input := by
  exact forall_non_negative_nulls_as_true_vs_non_null_filter.rewriteFilter
    in_name pre post input

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name ArrOptInt]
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
              forall_non_negative_nulls_as_true_vs_non_null_filterLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              forall_non_negative_nulls_as_true_vs_non_null_filterRhs))
          Pipeline.nil +++
        post)
      input := by
  exact forall_non_negative_nulls_as_true_vs_non_null_filter.rewriteWithColumnAdd
    in_name out_name pre post input

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name ArrOptInt]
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
                forall_non_negative_nulls_as_true_vs_non_null_filterLhs)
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
                forall_non_negative_nulls_as_true_vs_non_null_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact forall_non_negative_nulls_as_true_vs_non_null_filter.rewriteSelect
    in_name out_name pre post input

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name ArrOptInt]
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
                forall_non_negative_nulls_as_true_vs_non_null_filterLhs)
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
                forall_non_negative_nulls_as_true_vs_non_null_filterRhs)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact forall_non_negative_nulls_as_true_vs_non_null_filter.rewriteOrderBy
    in_name ascending pre post input

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name ArrOptInt]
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
                forall_non_negative_nulls_as_true_vs_non_null_filterLhs)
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
                forall_non_negative_nulls_as_true_vs_non_null_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact forall_non_negative_nulls_as_true_vs_non_null_filter.rewriteGroupBy
    in_name out_name pre post input

theorem forall_non_negative_nulls_as_true_vs_non_null_filter_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name ArrOptInt]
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
                forall_non_negative_nulls_as_true_vs_non_null_filterLhs)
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
                forall_non_negative_nulls_as_true_vs_non_null_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact forall_non_negative_nulls_as_true_vs_non_null_filter.rewriteDropDuplicates
    in_name key_name pre post input
