import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

lemma all_eraseDups_eq_of_decidable {α : Type} [DecidableEq α]
    (xs : List α) (p : α → Bool) :
    xs.all p = xs.eraseDups.all p := by
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.mem_eraseDups]

def forall_non_negative_distinct_invariantPred : Expr (Option Int) Bool :=
  Expr.or Expr.isNull (Expr.ge Expr.id (Expr.lit (some 0 : Option Int)))

def forall_non_negative_distinct_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.forall Expr.id forall_non_negative_distinct_invariantPred)
    (Expr.lit True)

def forall_non_negative_distinct_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.forall
      (Expr.compose Expr.id Expr.arrayDistinct)
      forall_non_negative_distinct_invariantPred)
    (Expr.lit True)

theorem forall_non_negative_distinct_invariant_funcEq :
    forall_non_negative_distinct_invariantLhs ≃
      forall_non_negative_distinct_invariantRhs := by
  intro x
  simp [forall_non_negative_distinct_invariantLhs,
    forall_non_negative_distinct_invariantRhs,
    forall_non_negative_distinct_invariantPred, runExpr]
  exact all_eraseDups_eq_of_decidable x fun x =>
    x.isNone || (compare x (some 0) == Ordering.gt ||
      compare x (some 0) == Ordering.eq)

def forall_non_negative_distinct_invariant :
    HoePair (List (Option Int)) Bool where
  lhs := forall_non_negative_distinct_invariantLhs
  rhs := forall_non_negative_distinct_invariantRhs
  funcEq := forall_non_negative_distinct_invariant_funcEq

theorem forall_non_negative_distinct_invariant_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof (name := col_name))
        Bool)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            forall_non_negative_distinct_invariant.lhs))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            forall_non_negative_distinct_invariant.rhs))
        Pipeline.nil +++ post) input :=
  forall_non_negative_distinct_invariant.rewriteWithColumnUpdate
    col_name pre post input

theorem forall_non_negative_distinct_invariant_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.filter
          ((Expr.byName in_name).compose
            forall_non_negative_distinct_invariant.lhs))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.filter
          ((Expr.byName in_name).compose
            forall_non_negative_distinct_invariant.rhs))
        Pipeline.nil +++ post) input :=
  forall_non_negative_distinct_invariant.rewriteFilter in_name pre post input

theorem forall_non_negative_distinct_invariant_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            forall_non_negative_distinct_invariant.lhs))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            forall_non_negative_distinct_invariant.rhs))
        Pipeline.nil +++ post) input :=
  forall_non_negative_distinct_invariant.rewriteWithColumnAdd
    in_name out_name pre post input

theorem forall_non_negative_distinct_invariant_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Bool }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.lhs)
            Expr.nilRow))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.rhs)
            Expr.nilRow))
        Pipeline.nil +++ post) input :=
  forall_non_negative_distinct_invariant.rewriteSelect
    in_name out_name pre post input

theorem forall_non_negative_distinct_invariant_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.lhs)
            ascending])
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.rhs)
            ascending])
        Pipeline.nil +++ post) input :=
  forall_non_negative_distinct_invariant.rewriteOrderBy
    in_name ascending pre post input

theorem forall_non_negative_distinct_invariant_rewriteGroupBy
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
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.lhs)
            Expr.nilRow))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.rhs)
            Expr.nilRow))
        Pipeline.nil +++ post) input :=
  forall_non_negative_distinct_invariant.rewriteGroupBy
    in_name out_name pre post input

theorem forall_non_negative_distinct_invariant_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    [DecidableEq (Row [{ name := key_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.lhs)
            Expr.nilRow))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose
              forall_non_negative_distinct_invariant.rhs)
            Expr.nilRow))
        Pipeline.nil +++ post) input :=
  forall_non_negative_distinct_invariant.rewriteDropDuplicates
    in_name key_name pre post input
