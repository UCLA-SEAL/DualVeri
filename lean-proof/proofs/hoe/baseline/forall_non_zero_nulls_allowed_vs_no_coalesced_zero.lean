import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs :
    Expr (List (Option Int)) Bool :=
  Expr.forall
    (Expr.coalesce Expr.id (Expr.lit ([] : List (Option Int))))
    (Expr.or Expr.isNull
      (Expr.ne (Expr.id : Expr (Option Int) (Option Int))
        (Expr.lit (some (0 : Int)))))

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs :
    Expr (List (Option Int)) Bool :=
  Expr.compose
    (Expr.arrayContains
      (Expr.transform
        (Expr.coalesce Expr.id (Expr.lit ([] : List (Option Int))))
        (Expr.coalesce (Expr.id : Expr (Option Int) (Option Int))
          (Expr.lit (some (1 : Int)))))
      (Expr.lit (some (some (0 : Int)))))
    Expr.not

lemma forall_non_zero_nulls_allowed_vs_no_coalesced_zero_int_beq_zero
    (n : Int) : (n == 0) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h
    simp
  · rw [decide_eq_false h]
    cases hb : (n == 0)
    · rfl
    · exfalso
      exact h (beq_iff_eq.mp hb)

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zeroFuncEq :
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs ≃
      forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs := by
  intro xs
  simp [forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs,
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs, runExpr]
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases x with
      | none => simp [ih]
      | some n =>
          simp [ih,
            forall_non_zero_nulls_allowed_vs_no_coalesced_zero_int_beq_zero]

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs
    {S : Schema} [FindCol S "arr" (List (Option Int))] :
    Expr (Row S) Bool :=
  Expr.compose (Expr.byName "arr")
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroLhs

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs
    {S : Schema} [FindCol S "arr" (List (Option Int))] :
    Expr (Row S) Bool :=
  Expr.compose (Expr.byName "arr")
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRhs

lemma forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowFuncEq
    {S : Schema} [FindCol S "arr" (List (Option Int))] :
    (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs :
      Expr (Row S) Bool) ≃
      forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs := by
  intro r
  simp [forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs,
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs, runExpr]
  cases h : runExpr (Expr.byName "arr" : Expr (Row S) (List (Option Int))) r with
  | none => simp
  | some xs =>
      exact forall_non_zero_nulls_allowed_vs_no_coalesced_zeroFuncEq xs

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyLhs
    {S : Schema} [FindCol S "arr" (List (Option Int))] :
    Expr (Row S) (Row [{ name := "key", type := Bool }]) :=
  Expr.consRow "key"
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs Expr.nilRow

noncomputable def forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyRhs
    {S : Schema} [FindCol S "arr" (List (Option Int))] :
    Expr (Row S) (Row [{ name := "key", type := Bool }]) :=
  Expr.consRow "key"
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs Expr.nilRow

lemma forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyFuncEq
    {S : Schema} [FindCol S "arr" (List (Option Int))] :
    (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyLhs :
      Expr (Row S) (Row [{ name := "key", type := Bool }])) ≃
      forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyRhs := by
  intro r
  simp [forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyLhs,
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyRhs, runExpr]
  rw [forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowFuncEq r]

lemma forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
    {In Out : Type} {IK OK : DataKind} {op opAlt : DFOp IK OK}
    (h : op ≈ opAlt) (pre : Pipeline In IK.toType)
    (post : Pipeline OK.toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt post) x := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv h post) (runPipeline pre x)

lemma forall_non_zero_nulls_allowed_vs_no_coalesced_zeroOrderByOpEquiv
    {S : Schema} [FindCol S "arr" (List (Option Int))] :
    DFOp.orderBy
        [SortKey.byExpr
          (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs :
            Expr (Row S) Bool) true] ≈
      DFOp.orderBy
        [SortKey.byExpr
          (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs :
            Expr (Row S) Bool) true] := by
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  have h1 := forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowFuncEq r1
  have h2 := forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowFuncEq r2
  simp [SortKey.lexCompare, SortKey.byExpr, h1, h2]

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_withColumnUpdate
    {In Out γ : Type} {S : Schema} (name : ColName)
    [FindCol S "arr" (List (Option Int))] [finder : FindCol S name γ]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Bool)).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs :
              Expr (Row S) Bool)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs :
              Expr (Row S) Bool)) post) x := by
  apply forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
  exact DFOp_withColumnUpdate_equiv_of_funext name
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowFuncEq

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_filter
    {In Out : Type} {S : Schema} [FindCol S "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline (DataKind.flat S).toType Out) (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs :
              Expr (Row S) Bool)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs :
              Expr (Row S) Bool)) post) x := by
  apply forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
  exact DFOp_filter_equiv_of_funext
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowFuncEq

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_withColumnAdd
    {In Out : Type} {S : Schema} (name : ColName)
    [FindCol S "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline (DataKind.flat (S ⊕ [⟨name, Bool⟩])).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs :
              Expr (Row S) Bool)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs :
              Expr (Row S) Bool)) post) x := by
  apply forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
  exact DFOp_withColumnAdd_equiv_of_funext name
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowFuncEq

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_select
    {In Out : Type} {S : Schema} [FindCol S "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline
      (DataKind.flat [{ name := "key", type := Bool }]).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyLhs :
              Expr (Row S) (Row [{ name := "key", type := Bool }])))
          post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyRhs :
              Expr (Row S) (Row [{ name := "key", type := Bool }])))
          post) x := by
  apply forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
  exact DFOp_select_equiv_of_funext
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyFuncEq

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_orderBy
    {In Out : Type} {S : Schema} [FindCol S "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline (DataKind.flat S).toType Out) (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowLhs :
                Expr (Row S) Bool) true]) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroRowRhs :
                Expr (Row S) Bool) true]) post) x := by
  apply forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
  exact forall_non_zero_nulls_allowed_vs_no_coalesced_zeroOrderByOpEquiv

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_groupBy
    {In Out : Type} {S : Schema} [FindCol S "arr" (List (Option Int))]
    [DecidableEq (Row [{ name := "key", type := Bool }])]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := "key", type := Bool }] S).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyLhs :
              Expr (Row S) (Row [{ name := "key", type := Bool }])))
          post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyRhs :
              Expr (Row S) (Row [{ name := "key", type := Bool }])))
          post) x := by
  apply forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
  exact DFOp_groupBy_equiv_of_funext
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyFuncEq

theorem forall_non_zero_nulls_allowed_vs_no_coalesced_zero_dropDuplicates
    {In Out : Type} {S : Schema} [FindCol S "arr" (List (Option Int))]
    [DecidableEq (Row [{ name := "key", type := Bool }])]
    (pre : Pipeline In (DataKind.flat S).toType)
    (post : Pipeline (DataKind.flat S).toType Out) (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyLhs :
              Expr (Row S) (Row [{ name := "key", type := Bool }])))
          post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyRhs :
              Expr (Row S) (Row [{ name := "key", type := Bool }])))
          post) x := by
  apply forall_non_zero_nulls_allowed_vs_no_coalesced_zero_context
  exact DFOp_dropDuplicates_equiv_of_funext
    forall_non_zero_nulls_allowed_vs_no_coalesced_zeroKeyFuncEq
