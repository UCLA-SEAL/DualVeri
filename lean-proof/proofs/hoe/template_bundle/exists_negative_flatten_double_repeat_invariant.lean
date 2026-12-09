import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def exists_negative_flatten_double_repeat_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists
    ((Expr.arrayCompact
        (Expr.transform (Expr.id : Expr (List (Option Int)) (List (Option Int)))
          (Expr.arrayRepeat (Expr.id : Expr (Option Int) (Option Int))
            (Expr.lit (2 : Int))))).compose Expr.flatten)
    (Expr.lt (Expr.id : Expr (Option (Option Int)) (Option (Option Int)))
      (Expr.lit (some (some (0 : Int)))))

noncomputable def exists_negative_flatten_double_repeat_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists (Expr.id : Expr (List (Option Int)) (List (Option Int)))
    (Expr.lt (Expr.id : Expr (Option Int) (Option Int))
      (Expr.lit (some (0 : Int))))

theorem exists_negative_flatten_double_repeat_invariant_funcEq :
    exists_negative_flatten_double_repeat_invariantLhs ≃
      exists_negative_flatten_double_repeat_invariantRhs := by
  intro input
  unfold exists_negative_flatten_double_repeat_invariantLhs
  unfold exists_negative_flatten_double_repeat_invariantRhs
  simp [runExpr]
  induction input with
  | nil => simp
  | cons x xs ih =>
      have h : compare (some x) (some (some (0 : Int))) =
          compare x (some (0 : Int)) := by
        cases x <;> simp [compare]
      simp [List.any, ih, h]

noncomputable def exists_negative_flatten_double_repeat_invariant :
    HoePair (List (Option Int)) Bool where
  lhs := exists_negative_flatten_double_repeat_invariantLhs
  rhs := exists_negative_flatten_double_repeat_invariantRhs
  funcEq := exists_negative_flatten_double_repeat_invariant_funcEq

theorem exists_negative_flatten_double_repeat_invariant_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type} (col_name : ColName)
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
                exists_negative_flatten_double_repeat_invariantLhs))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                exists_negative_flatten_double_repeat_invariantRhs))
            Pipeline.nil +++ post)
        input := by
  exact exists_negative_flatten_double_repeat_invariant.rewriteWithColumnUpdate
    col_name pre post input

theorem exists_negative_flatten_double_repeat_invariant_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.filter
              ((Expr.byName in_name).compose
                exists_negative_flatten_double_repeat_invariantLhs))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.filter
              ((Expr.byName in_name).compose
                exists_negative_flatten_double_repeat_invariantRhs))
            Pipeline.nil +++ post)
        input := by
  exact exists_negative_flatten_double_repeat_invariant.rewriteFilter
    in_name pre post input

theorem exists_negative_flatten_double_repeat_invariant_rewriteWithColumnAdd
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
                exists_negative_flatten_double_repeat_invariantLhs))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                exists_negative_flatten_double_repeat_invariantRhs))
            Pipeline.nil +++ post)
        input := by
  exact exists_negative_flatten_double_repeat_invariant.rewriteWithColumnAdd
    in_name out_name pre post input

theorem exists_negative_flatten_double_repeat_invariant_rewriteSelect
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
                  exists_negative_flatten_double_repeat_invariantLhs)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  exists_negative_flatten_double_repeat_invariantRhs)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input := by
  exact exists_negative_flatten_double_repeat_invariant.rewriteSelect
    in_name out_name pre post input

theorem exists_negative_flatten_double_repeat_invariant_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))] [Ord Bool]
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
                  exists_negative_flatten_double_repeat_invariantLhs)
                ascending])
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose
                  exists_negative_flatten_double_repeat_invariantRhs)
                ascending])
            Pipeline.nil +++ post)
        input := by
  exact exists_negative_flatten_double_repeat_invariant.rewriteOrderBy
    in_name ascending pre post input

theorem exists_negative_flatten_double_repeat_invariant_rewriteGroupBy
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
                  exists_negative_flatten_double_repeat_invariantLhs)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  exists_negative_flatten_double_repeat_invariantRhs)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input := by
  exact exists_negative_flatten_double_repeat_invariant.rewriteGroupBy
    in_name out_name pre post input

theorem exists_negative_flatten_double_repeat_invariant_rewriteDropDuplicates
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
                  exists_negative_flatten_double_repeat_invariantLhs)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose
                  exists_negative_flatten_double_repeat_invariantRhs)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input := by
  exact exists_negative_flatten_double_repeat_invariant.rewriteDropDuplicates
    in_name key_name pre post input
