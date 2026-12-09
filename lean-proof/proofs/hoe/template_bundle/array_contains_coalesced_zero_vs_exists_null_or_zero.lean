import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def array_contains_coalesced_zero_vs_exists_null_or_zeroLhs :
    Expr (List (Option Int)) Bool :=
  Expr.arrayContains
    (Expr.transform Expr.id
      (Expr.coalesce
        (Expr.when
          (Expr.eq (Expr.id : Expr (Option Int) (Option Int))
            (Expr.lit (some (0 : Int))))
          (Expr.lit (0 : Int))
          (Expr.null : Expr (Option Int) Int))
        (Expr.when Expr.isNull
          (Expr.lit (0 : Int))
          (Expr.null : Expr (Option Int) Int))))
    (Expr.lit (some (0 : Int)))

def array_contains_coalesced_zero_vs_exists_null_or_zeroRhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists Expr.id
    (Expr.or Expr.isNull
      (Expr.eq (Expr.id : Expr (Option Int) (Option Int))
        (Expr.lit (some (0 : Int)))))

set_option linter.flexible false in
theorem array_contains_coalesced_zero_vs_exists_null_or_zero_funcEq :
    array_contains_coalesced_zero_vs_exists_null_or_zeroLhs ≃
      array_contains_coalesced_zero_vs_exists_null_or_zeroRhs := by
  intro xs
  simp [array_contains_coalesced_zero_vs_exists_null_or_zeroLhs,
    array_contains_coalesced_zero_vs_exists_null_or_zeroRhs, runExpr]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases x with
      | none => simp [ih]
      | some val =>
          by_cases h : val = 0
          · simp [h, ih]
          · simp [h, ih]

def array_contains_coalesced_zero_vs_exists_null_or_zero :
    HoePair (List (Option Int)) Bool where
  lhs := array_contains_coalesced_zero_vs_exists_null_or_zeroLhs
  rhs := array_contains_coalesced_zero_vs_exists_null_or_zeroRhs
  funcEq := array_contains_coalesced_zero_vs_exists_null_or_zero_funcEq

theorem array_contains_coalesced_zero_vs_exists_null_or_zero_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt
        (FindCol.proof (RowSchema := RowSchema) (name := col_name)
          (ColType := List (Option Int))) Bool)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_contains_coalesced_zero_vs_exists_null_or_zero.lhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              array_contains_coalesced_zero_vs_exists_null_or_zero.rhs))
          Pipeline.nil +++ post)
      input := by
  exact (array_contains_coalesced_zero_vs_exists_null_or_zero).rewriteWithColumnUpdate
    col_name pre post input

theorem array_contains_coalesced_zero_vs_exists_null_or_zero_filter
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
              array_contains_coalesced_zero_vs_exists_null_or_zero.lhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              array_contains_coalesced_zero_vs_exists_null_or_zero.rhs))
          Pipeline.nil +++ post)
      input := by
  exact (array_contains_coalesced_zero_vs_exists_null_or_zero).rewriteFilter
    in_name pre post input

theorem array_contains_coalesced_zero_vs_exists_null_or_zero_withColumnAdd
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
              array_contains_coalesced_zero_vs_exists_null_or_zero.lhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              array_contains_coalesced_zero_vs_exists_null_or_zero.rhs))
          Pipeline.nil +++ post)
      input := by
  exact (array_contains_coalesced_zero_vs_exists_null_or_zero).rewriteWithColumnAdd
    in_name out_name pre post input

theorem array_contains_coalesced_zero_vs_exists_null_or_zero_select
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
                array_contains_coalesced_zero_vs_exists_null_or_zero.lhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_contains_coalesced_zero_vs_exists_null_or_zero.rhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact (array_contains_coalesced_zero_vs_exists_null_or_zero).rewriteSelect
    in_name out_name pre post input

theorem array_contains_coalesced_zero_vs_exists_null_or_zero_orderBy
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
                array_contains_coalesced_zero_vs_exists_null_or_zero.lhs)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                array_contains_coalesced_zero_vs_exists_null_or_zero.rhs)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact (array_contains_coalesced_zero_vs_exists_null_or_zero).rewriteOrderBy
    in_name ascending pre post input

theorem array_contains_coalesced_zero_vs_exists_null_or_zero_groupBy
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
                array_contains_coalesced_zero_vs_exists_null_or_zero.lhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                array_contains_coalesced_zero_vs_exists_null_or_zero.rhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact (array_contains_coalesced_zero_vs_exists_null_or_zero).rewriteGroupBy
    in_name out_name pre post input

theorem array_contains_coalesced_zero_vs_exists_null_or_zero_dropDuplicates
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
                array_contains_coalesced_zero_vs_exists_null_or_zero.lhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                array_contains_coalesced_zero_vs_exists_null_or_zero.rhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact (array_contains_coalesced_zero_vs_exists_null_or_zero).rewriteDropDuplicates
    in_name key_name pre post input
