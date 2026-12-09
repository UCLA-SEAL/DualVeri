import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def size_array_repeat_negative_filter_countLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.arrayRepeat
      (Expr.lit (0 : Int) : Expr (List (Option Int)) Int)
      (Expr.compose
        (Expr.compose
          (Expr.filter
            (Expr.id : Expr (List (Option Int)) (List (Option Int)))
            (Expr.lt
              (Expr.id : Expr (Option Int) (Option Int))
              (Expr.lit (some (0 : Int)) :
                Expr (Option Int) (Option Int))))
          (Expr.size : Expr (List (Option Int)) Nat))
        (Expr.cast : Expr Nat Int)))
    (Expr.size : Expr (List (Option Int)) Nat)

noncomputable def size_array_repeat_negative_filter_countRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.id : Expr (List (Option Int)) (List (Option Int)))
      (Expr.lt
        (Expr.id : Expr (Option Int) (Option Int))
        (Expr.lit (some (0 : Int)) : Expr (Option Int) (Option Int))))
    (Expr.size : Expr (List (Option Int)) Nat)

theorem size_array_repeat_negative_filter_count_funcEq :
    size_array_repeat_negative_filter_countLhs ≃
      size_array_repeat_negative_filter_countRhs := by
  intro xs
  simp [runExpr, Castable.cast, size_array_repeat_negative_filter_countLhs,
    size_array_repeat_negative_filter_countRhs]

noncomputable def size_array_repeat_negative_filter_count :
    HoePair (List (Option Int)) Nat where
  lhs := size_array_repeat_negative_filter_countLhs
  rhs := size_array_repeat_negative_filter_countRhs
  funcEq := size_array_repeat_negative_filter_count_funcEq

theorem size_array_repeat_negative_filter_count_withColumnUpdate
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
              size_array_repeat_negative_filter_count.lhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              size_array_repeat_negative_filter_count.rhs))
          Pipeline.nil +++ post)
      input := by
  exact size_array_repeat_negative_filter_count.rewriteWithColumnUpdate
    col_name pre post input

theorem size_array_repeat_negative_filter_count_withColumnAdd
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
              size_array_repeat_negative_filter_count.lhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              size_array_repeat_negative_filter_count.rhs))
          Pipeline.nil +++ post)
      input := by
  exact size_array_repeat_negative_filter_count.rewriteWithColumnAdd
    in_name out_name pre post input

theorem size_array_repeat_negative_filter_count_select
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
                size_array_repeat_negative_filter_count.lhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_array_repeat_negative_filter_count.rhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact size_array_repeat_negative_filter_count.rewriteSelect
    in_name out_name pre post input

theorem size_array_repeat_negative_filter_count_orderBy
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
                size_array_repeat_negative_filter_count.lhs)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                size_array_repeat_negative_filter_count.rhs)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact size_array_repeat_negative_filter_count.rewriteOrderBy
    in_name ascending pre post input

theorem size_array_repeat_negative_filter_count_groupBy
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
                size_array_repeat_negative_filter_count.lhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                size_array_repeat_negative_filter_count.rhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact size_array_repeat_negative_filter_count.rewriteGroupBy
    in_name out_name pre post input

theorem size_array_repeat_negative_filter_count_dropDuplicates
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
                size_array_repeat_negative_filter_count.lhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                size_array_repeat_negative_filter_count.rhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact size_array_repeat_negative_filter_count.rewriteDropDuplicates
    in_name key_name pre post input
