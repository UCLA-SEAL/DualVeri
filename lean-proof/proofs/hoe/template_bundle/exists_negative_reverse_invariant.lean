import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def exists_negative_reverse_invariantPred :
    Expr (Option Int) Bool :=
  Expr.and Expr.isNotNull
    (Expr.lt (Expr.id : Expr (Option Int) (Option Int))
      (Expr.lit (some (0 : Int))))

noncomputable def exists_negative_reverse_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists Expr.id exists_negative_reverse_invariantPred

noncomputable def exists_negative_reverse_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists (Expr.compose Expr.id Expr.reverse)
    exists_negative_reverse_invariantPred

theorem exists_negative_reverse_invariant_funcEq :
    exists_negative_reverse_invariantLhs ≃
      exists_negative_reverse_invariantRhs := by
  intro xs
  unfold exists_negative_reverse_invariantLhs
  unfold exists_negative_reverse_invariantRhs
  unfold exists_negative_reverse_invariantPred
  simp [runExpr, List.any_reverse]

noncomputable def exists_negative_reverse_invariant :
    HoePair (List (Option Int)) Bool where
  lhs := exists_negative_reverse_invariantLhs
  rhs := exists_negative_reverse_invariantRhs
  funcEq := exists_negative_reverse_invariant_funcEq

theorem exists_negative_reverse_invariant_rewriteWithColumnUpdate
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
              exists_negative_reverse_invariantLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              exists_negative_reverse_invariantRhs))
          Pipeline.nil +++ post)
      input :=
  exists_negative_reverse_invariant.rewriteWithColumnUpdate
    col_name pre post input

theorem exists_negative_reverse_invariant_rewriteFilter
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
              exists_negative_reverse_invariantLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              exists_negative_reverse_invariantRhs))
          Pipeline.nil +++ post)
      input :=
  exists_negative_reverse_invariant.rewriteFilter in_name pre post input

theorem exists_negative_reverse_invariant_rewriteWithColumnAdd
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
              exists_negative_reverse_invariantLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              exists_negative_reverse_invariantRhs))
          Pipeline.nil +++ post)
      input :=
  exists_negative_reverse_invariant.rewriteWithColumnAdd
    in_name out_name pre post input

theorem exists_negative_reverse_invariant_rewriteSelect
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
                exists_negative_reverse_invariantLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                exists_negative_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  exists_negative_reverse_invariant.rewriteSelect
    in_name out_name pre post input

theorem exists_negative_reverse_invariant_rewriteOrderBy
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
                exists_negative_reverse_invariantLhs)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                exists_negative_reverse_invariantRhs)
              ascending])
          Pipeline.nil +++ post)
      input :=
  exists_negative_reverse_invariant.rewriteOrderBy
    in_name ascending pre post input

theorem exists_negative_reverse_invariant_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := out_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Bool }]
        RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                exists_negative_reverse_invariantLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                exists_negative_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  exists_negative_reverse_invariant.rewriteGroupBy
    in_name out_name pre post input

theorem exists_negative_reverse_invariant_rewriteDropDuplicates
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
                exists_negative_reverse_invariantLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                exists_negative_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  exists_negative_reverse_invariant.rewriteDropDuplicates
    in_name key_name pre post input
