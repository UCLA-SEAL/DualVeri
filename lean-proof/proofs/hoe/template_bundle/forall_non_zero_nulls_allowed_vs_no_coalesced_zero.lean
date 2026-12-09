import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.HOE

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs :
    Expr (List (Option Int)) Bool :=
  Expr.forall
    (Expr.coalesce Expr.id (Expr.lit ([] : List (Option Int))))
    (Expr.or Expr.isNull (Expr.ne Expr.id (Expr.lit (some (0 : Int)))))

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs :
    Expr (List (Option Int)) Bool :=
  Expr.compose
    (Expr.arrayContains
      (Expr.transform
        (Expr.coalesce Expr.id (Expr.lit ([] : List (Option Int))))
        (Expr.coalesce Expr.id (Expr.lit (some (1 : Int)))))
      (Expr.lit (some (some (0 : Int)))))
    Expr.not

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_helper
    (xs : List (Option Int)) :
    (xs.all fun x => x.isNone || !decide (x = some (0 : Int))) =
      !(xs.any ((fun x => decide (x = some (some (0 : Int)))) ∘
        fun x => some x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases x with
      | none => simp [ih]
      | some n =>
          cases n with
          | ofNat m => cases m <;> simp [ih]
          | negSucc m => simp [ih]

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_funcEq :
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs ≃
      forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs := by
  intro xs
  simp [forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs,
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs, runExpr,
    Bool.beq_eq_decide_eq,
    forall_non_zero_nulls_allowed_vs_no_coalesced_zero_helper]

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zero :
    HoePair (List (Option Int)) Bool where
  lhs := forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs
  rhs := forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs
  funcEq := forall_non_zero_nulls_allowed_vs_no_coalesced_zero_funcEq

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Bool)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs))
          Pipeline.nil +++ post)
      input := by
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zero
    |>.rewriteWithColumnUpdate col_name pre post input

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_filter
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
              forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            ((Expr.byName in_name).compose
              forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs))
          Pipeline.nil +++ post)
      input := by
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zero
    |>.rewriteFilter in_name pre post input

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_withColumnAdd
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
              forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs))
          Pipeline.nil +++ post)
      input := by
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zero
    |>.rewriteWithColumnAdd in_name out_name pre post input

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name (List (Option Int))]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Bool }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zero
    |>.rewriteSelect in_name out_name pre post input

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_orderBy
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
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zero
    |>.rewriteOrderBy in_name ascending pre post input

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_groupBy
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
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zero
    |>.rewriteGroupBy in_name out_name pre post input

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_dropDuplicates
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
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zero
    |>.rewriteDropDuplicates in_name key_name pre post input
