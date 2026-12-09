import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def size_array_except_by_distinct_is_zeroLhs :
    Expr (List (Option Int)) Nat :=
  (Expr.arrayExcept
      (Expr.id : Expr (List (Option Int)) (List (Option Int)))
      (Expr.arrayDistinct : Expr (List (Option Int)) (List (Option Int))))
    |>.compose Expr.size

def size_array_except_by_distinct_is_zeroRhs :
    Expr (List (Option Int)) Nat :=
  Expr.lit 0

theorem size_array_except_by_distinct_is_zero_funcEq :
    size_array_except_by_distinct_is_zeroLhs ≃
      size_array_except_by_distinct_is_zeroRhs := by
  intro xs
  simp [size_array_except_by_distinct_is_zeroLhs,
    size_array_except_by_distinct_is_zeroRhs, runExpr]
  have hfilter : List.filter (fun e => !decide (e ∈ xs)) xs = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp [ha]
  simp [hfilter]

def size_array_except_by_distinct_is_zero :
    HoePair (List (Option Int)) Nat where
  lhs := size_array_except_by_distinct_is_zeroLhs
  rhs := size_array_except_by_distinct_is_zeroRhs
  funcEq := size_array_except_by_distinct_is_zero_funcEq

theorem size_array_except_by_distinct_is_zero_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline _ PostOutput) (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_array_except_by_distinct_is_zeroLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_array_except_by_distinct_is_zeroRhs))
          Pipeline.nil +++
        post)
      input := by
  exact size_array_except_by_distinct_is_zero.rewriteWithColumnUpdate
    col_name pre post input

theorem size_array_except_by_distinct_is_zero_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline _ PostOutput) (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_array_except_by_distinct_is_zeroLhs))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_array_except_by_distinct_is_zeroRhs))
          Pipeline.nil +++
        post)
      input := by
  exact size_array_except_by_distinct_is_zero.rewriteWithColumnAdd
    in_name out_name pre post input

theorem size_array_except_by_distinct_is_zero_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline _ PostOutput) (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_array_except_by_distinct_is_zeroLhs)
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
                size_array_except_by_distinct_is_zeroRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact size_array_except_by_distinct_is_zero.rewriteSelect
    in_name out_name pre post input

theorem size_array_except_by_distinct_is_zero_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline _ PostOutput) (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                size_array_except_by_distinct_is_zeroLhs)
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
                size_array_except_by_distinct_is_zeroRhs)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact size_array_except_by_distinct_is_zero.rewriteOrderBy
    in_name ascending pre post input

theorem size_array_except_by_distinct_is_zero_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline _ PostOutput) (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_array_except_by_distinct_is_zeroLhs)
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
                size_array_except_by_distinct_is_zeroRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact size_array_except_by_distinct_is_zero.rewriteGroupBy
    in_name out_name pre post input

theorem size_array_except_by_distinct_is_zero_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Nat }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline _ PostOutput) (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                size_array_except_by_distinct_is_zeroLhs)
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
                size_array_except_by_distinct_is_zeroRhs)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact size_array_except_by_distinct_is_zero.rewriteDropDuplicates
    in_name key_name pre post input
