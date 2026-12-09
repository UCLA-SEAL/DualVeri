import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def count_null_filter_vs_size_minus_non_null_filterLhs :
    Expr (List (Option Int)) Nat :=
  (Expr.filter Expr.id Expr.isNull).compose Expr.size

def count_null_filter_vs_size_minus_non_null_filterRhs :
    Expr (List (Option Int)) Nat :=
  Expr.sub Expr.size
    ((Expr.filter Expr.id Expr.isNotNull).compose Expr.size)

theorem count_null_filter_vs_size_minus_non_null_filter_funcEq :
    count_null_filter_vs_size_minus_non_null_filterLhs ≃
      count_null_filter_vs_size_minus_non_null_filterRhs := by
  intro xs
  unfold count_null_filter_vs_size_minus_non_null_filterLhs
  unfold count_null_filter_vs_size_minus_non_null_filterRhs
  simp [runExpr]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases x
      · simp [List.filter, ih]
        rw [Nat.succ_sub (List.length_filter_le (fun x => x.isSome) xs)]
      · simp [List.filter, ih]

def count_null_filter_vs_size_minus_non_null_filter :
    HoePair (List (Option Int)) Nat where
  lhs := count_null_filter_vs_size_minus_non_null_filterLhs
  rhs := count_null_filter_vs_size_minus_non_null_filterRhs
  funcEq := count_null_filter_vs_size_minus_non_null_filter_funcEq

theorem count_null_filter_vs_size_minus_non_null_filter_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (Schema.replaceAt
            (FindCol.proof (ColType := List (Option Int))) Nat)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                count_null_filter_vs_size_minus_non_null_filterLhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                count_null_filter_vs_size_minus_non_null_filterRhs))
            Pipeline.nil +++
          post)
        input := by
  exact count_null_filter_vs_size_minus_non_null_filter.rewriteWithColumnUpdate
    col_name pre post input

theorem count_null_filter_vs_size_minus_non_null_filter_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                count_null_filter_vs_size_minus_non_null_filterLhs))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                count_null_filter_vs_size_minus_non_null_filterRhs))
            Pipeline.nil +++
          post)
        input := by
  exact count_null_filter_vs_size_minus_non_null_filter.rewriteWithColumnAdd
    in_name out_name pre post input

theorem count_null_filter_vs_size_minus_non_null_filter_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline (DataKind.flat [{ name := out_name, type := Nat }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  count_null_filter_vs_size_minus_non_null_filterLhs)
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
                  count_null_filter_vs_size_minus_non_null_filterRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact count_null_filter_vs_size_minus_non_null_filter.rewriteSelect
    in_name out_name pre post input

theorem count_null_filter_vs_size_minus_non_null_filter_orderBy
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
                  count_null_filter_vs_size_minus_non_null_filterLhs)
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
                  count_null_filter_vs_size_minus_non_null_filterRhs)
                ascending])
            Pipeline.nil +++
          post)
        input := by
  exact count_null_filter_vs_size_minus_non_null_filter.rewriteOrderBy
    in_name ascending pre post input

theorem count_null_filter_vs_size_minus_non_null_filter_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := Nat }] RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  count_null_filter_vs_size_minus_non_null_filterLhs)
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
                  count_null_filter_vs_size_minus_non_null_filterRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact count_null_filter_vs_size_minus_non_null_filter.rewriteGroupBy
    in_name out_name pre post input

theorem count_null_filter_vs_size_minus_non_null_filter_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose
                  count_null_filter_vs_size_minus_non_null_filterLhs)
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
                  count_null_filter_vs_size_minus_non_null_filterRhs)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact count_null_filter_vs_size_minus_non_null_filter.rewriteDropDuplicates
    in_name key_name pre post input
