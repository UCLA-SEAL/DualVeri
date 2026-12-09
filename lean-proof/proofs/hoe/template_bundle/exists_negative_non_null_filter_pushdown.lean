import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

abbrev ArrOptInt : Type := List (Option Int)

noncomputable def exists_negative_non_null_filter_pushdownLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.exists
      (Expr.filter
        (Expr.id : Expr ArrOptInt ArrOptInt)
        (Expr.isNotNull : Expr (Option Int) Bool))
      (Expr.lt
        (Expr.id : Expr (Option Int) (Option Int))
        (Expr.lit (some 0) : Expr (Option Int) (Option Int))))
    (Expr.lit false)

noncomputable def exists_negative_non_null_filter_pushdownRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.exists
      (Expr.id : Expr ArrOptInt ArrOptInt)
      (Expr.and
        (Expr.isNotNull : Expr (Option Int) Bool)
        (Expr.lt
          (Expr.id : Expr (Option Int) (Option Int))
          (Expr.lit (some 0) : Expr (Option Int) (Option Int)))))
    (Expr.lit false)

theorem exists_negative_non_null_filter_pushdown_funcEq :
    exists_negative_non_null_filter_pushdownLhs ≃
      exists_negative_non_null_filter_pushdownRhs := by
  intro xs
  induction xs with
  | nil =>
      simp [exists_negative_non_null_filter_pushdownLhs,
        exists_negative_non_null_filter_pushdownRhs, runExpr]
  | cons x xs ih =>
      cases x <;>
        simp [exists_negative_non_null_filter_pushdownLhs,
          exists_negative_non_null_filter_pushdownRhs, runExpr]

noncomputable def exists_negative_non_null_filter_pushdown :
    HoePair (List (Option Int)) Bool where
  lhs := exists_negative_non_null_filter_pushdownLhs
  rhs := exists_negative_non_null_filter_pushdownRhs
  funcEq := exists_negative_non_null_filter_pushdown_funcEq

theorem exists_negative_non_null_filter_pushdown_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name ArrOptInt]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt
          (FindCol.proof (RowSchema := RowSchema) (name := col_name)
            (ColType := ArrOptInt)) Bool)).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              exists_negative_non_null_filter_pushdownLhs)) Pipeline.nil +++
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              exists_negative_non_null_filter_pushdownRhs)) Pipeline.nil +++
          post) input :=
  exists_negative_non_null_filter_pushdown.rewriteWithColumnUpdate
    col_name pre post input

theorem exists_negative_non_null_filter_pushdown_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name ArrOptInt]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              exists_negative_non_null_filter_pushdownLhs)) Pipeline.nil +++
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              exists_negative_non_null_filter_pushdownRhs)) Pipeline.nil +++
          post) input :=
  exists_negative_non_null_filter_pushdown.rewriteFilter in_name pre post input

theorem exists_negative_non_null_filter_pushdown_rewriteWithColumnAdd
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
            ((Expr.byName in_name).compose
              exists_negative_non_null_filter_pushdownLhs)) Pipeline.nil +++
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              exists_negative_non_null_filter_pushdownRhs)) Pipeline.nil +++
          post) input :=
  exists_negative_non_null_filter_pushdown.rewriteWithColumnAdd
    in_name out_name pre post input

theorem exists_negative_non_null_filter_pushdown_rewriteSelect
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
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownLhs)
              Expr.nilRow)) Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownRhs)
              Expr.nilRow)) Pipeline.nil +++ post) input :=
  exists_negative_non_null_filter_pushdown.rewriteSelect
    in_name out_name pre post input

theorem exists_negative_non_null_filter_pushdown_rewriteOrderBy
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
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownLhs) ascending])
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownRhs) ascending])
          Pipeline.nil +++ post) input :=
  exists_negative_non_null_filter_pushdown.rewriteOrderBy
    in_name ascending pre post input

theorem exists_negative_non_null_filter_pushdown_rewriteGroupBy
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
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownLhs)
              Expr.nilRow)) Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownRhs)
              Expr.nilRow)) Pipeline.nil +++ post) input :=
  exists_negative_non_null_filter_pushdown.rewriteGroupBy
    in_name out_name pre post input

theorem exists_negative_non_null_filter_pushdown_rewriteDropDuplicates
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
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownLhs)
              Expr.nilRow)) Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                exists_negative_non_null_filter_pushdownRhs)
              Expr.nilRow)) Pipeline.nil +++ post) input :=
  exists_negative_non_null_filter_pushdown.rewriteDropDuplicates
    in_name key_name pre post input
