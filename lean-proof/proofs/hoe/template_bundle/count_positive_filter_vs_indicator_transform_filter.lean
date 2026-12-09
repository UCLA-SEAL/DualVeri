import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def count_positive_filter_vs_indicator_transform_filterLhs :
    Expr (List (Option Int)) Nat :=
  (Expr.filter Expr.id
    (Expr.gt Expr.id (Expr.lit (some (0 : Int))))).compose
    Expr.size

noncomputable def count_positive_filter_vs_indicator_transform_filterRhs :
    Expr (List (Option Int)) Nat :=
  (Expr.filter
    (Expr.transform Expr.id
      (Expr.when (Expr.gt Expr.id (Expr.lit (some (0 : Int))))
        (Expr.lit (1 : Int))
        (Expr.lit (0 : Int))))
    (Expr.eq Expr.id (Expr.lit (some (1 : Int))))).compose
    Expr.size

private theorem count_positive_filter_vs_indicator_transform_filter_len
    (xs : List (Option Int)) :
    (List.filter (fun x => compare x (some (0 : Int)) == Ordering.gt)
        xs).length =
      (List.filter (fun x => x == some (1 : Int))
        (List.map
          (fun x =>
            if compare x (some (0 : Int)) = Ordering.gt then
              some (1 : Int)
            else
              some (0 : Int))
          xs)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      by_cases h : compare x (some (0 : Int)) = Ordering.gt
      · simp [h, ih]
      · simp [h, ih]

theorem count_positive_filter_vs_indicator_transform_filter_funcEq :
    count_positive_filter_vs_indicator_transform_filterLhs ≃
      count_positive_filter_vs_indicator_transform_filterRhs := by
  intro xs
  simpa [count_positive_filter_vs_indicator_transform_filterLhs,
    count_positive_filter_vs_indicator_transform_filterRhs, runExpr]
    using count_positive_filter_vs_indicator_transform_filter_len xs

noncomputable def count_positive_filter_vs_indicator_transform_filter :
    HoePair (List (Option Int)) Nat where
  lhs := count_positive_filter_vs_indicator_transform_filterLhs
  rhs := count_positive_filter_vs_indicator_transform_filterRhs
  funcEq := count_positive_filter_vs_indicator_transform_filter_funcEq

theorem count_positive_filter_vs_indicator_transform_filter_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof) Nat)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              count_positive_filter_vs_indicator_transform_filterLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              count_positive_filter_vs_indicator_transform_filterRhs))
          Pipeline.nil +++ post)
      input := by
  exact
    count_positive_filter_vs_indicator_transform_filter.rewriteWithColumnUpdate
      col_name pre post input

theorem count_positive_filter_vs_indicator_transform_filter_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Nat }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              count_positive_filter_vs_indicator_transform_filterLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              count_positive_filter_vs_indicator_transform_filterRhs))
          Pipeline.nil +++ post)
      input := by
  exact
    count_positive_filter_vs_indicator_transform_filter.rewriteWithColumnAdd
      in_name out_name pre post input

theorem count_positive_filter_vs_indicator_transform_filter_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Nat }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                count_positive_filter_vs_indicator_transform_filterLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                count_positive_filter_vs_indicator_transform_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact
    count_positive_filter_vs_indicator_transform_filter.rewriteSelect
      in_name out_name pre post input

theorem count_positive_filter_vs_indicator_transform_filter_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [Ord Nat]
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
                count_positive_filter_vs_indicator_transform_filterLhs)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                count_positive_filter_vs_indicator_transform_filterRhs)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact
    count_positive_filter_vs_indicator_transform_filter.rewriteOrderBy
      in_name ascending pre post input

theorem count_positive_filter_vs_indicator_transform_filter_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Nat }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                count_positive_filter_vs_indicator_transform_filterLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                count_positive_filter_vs_indicator_transform_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact
    count_positive_filter_vs_indicator_transform_filter.rewriteGroupBy
      in_name out_name pre post input

theorem count_positive_filter_vs_indicator_transform_filter_dropDuplicates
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
                count_positive_filter_vs_indicator_transform_filterLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                count_positive_filter_vs_indicator_transform_filterRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact
    count_positive_filter_vs_indicator_transform_filter.rewriteDropDuplicates
      in_name key_name pre post input
