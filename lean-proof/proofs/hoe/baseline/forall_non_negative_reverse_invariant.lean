import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def forall_non_negative_reverse_invariantPred :
    Expr (Option Int) Bool :=
  Expr.ge Expr.id (Expr.lit (some (0 : Int)))

noncomputable def forall_non_negative_reverse_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.forall
      (Expr.compose Expr.reverse Expr.id)
      forall_non_negative_reverse_invariantPred)
    (Expr.lit false)

noncomputable def forall_non_negative_reverse_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.forall
      Expr.id
      forall_non_negative_reverse_invariantPred)
    (Expr.lit false)

theorem forall_non_negative_reverse_invariantFuncEq :
    forall_non_negative_reverse_invariantLhs ≃
      forall_non_negative_reverse_invariantRhs := by
  intro xs
  unfold forall_non_negative_reverse_invariantLhs
    forall_non_negative_reverse_invariantRhs
    forall_non_negative_reverse_invariantPred
  simp [runExpr]

theorem forall_non_negative_reverse_invariantComposeFuncEq {γ : Type}
    (arr : Expr γ (List (Option Int))) :
    Expr.compose arr forall_non_negative_reverse_invariantLhs ≃
      Expr.compose arr forall_non_negative_reverse_invariantRhs := by
  intro x
  unfold forall_non_negative_reverse_invariantLhs
    forall_non_negative_reverse_invariantRhs
    forall_non_negative_reverse_invariantPred
  simp [runExpr]

theorem forall_non_negative_reverse_invariantRowFuncEq {γ : Type}
    (name : ColName) (arr : Expr γ (List (Option Int))) :
    Expr.consRow name
        (Expr.compose arr forall_non_negative_reverse_invariantLhs)
        Expr.nilRow ≃
      Expr.consRow name
        (Expr.compose arr forall_non_negative_reverse_invariantRhs)
        Expr.nilRow := by
  intro x
  unfold forall_non_negative_reverse_invariantLhs
    forall_non_negative_reverse_invariantRhs
    forall_non_negative_reverse_invariantPred
  simp [runExpr]

theorem pipeline_eq_of_op_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op Pipeline.nil +++ post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt Pipeline.nil +++ post) x := by
  rw [runPipeline_append]
  rw [runPipeline_append]
  rw [runPipeline_append]
  rw [runPipeline_append]
  change runPipeline post (runDFOp op (runPipeline pre x)) =
    runPipeline post (runDFOp opAlt (runPipeline pre x))
  rw [h]

theorem forall_non_negative_reverse_invariant_filter
    {RowSchema : Schema} {In Out : Type}
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (Expr.compose arr forall_non_negative_reverse_invariantLhs))
          Pipeline.nil +++ post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (Expr.compose arr forall_non_negative_reverse_invariantRhs))
          Pipeline.nil +++ post) x := by
  apply pipeline_eq_of_op_equiv pre post
  exact DFOp_filter_equiv_of_funext
    (forall_non_negative_reverse_invariantComposeFuncEq arr)

theorem forall_non_negative_reverse_invariant_withColumnAdd
    {RowSchema : Schema} {In Out : Type}
    (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := Bool }])).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arr forall_non_negative_reverse_invariantLhs))
          Pipeline.nil +++ post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose arr forall_non_negative_reverse_invariantRhs))
          Pipeline.nil +++ post) x := by
  apply pipeline_eq_of_op_equiv pre post
  exact DFOp_withColumnAdd_equiv_of_funext name
    (forall_non_negative_reverse_invariantComposeFuncEq arr)

theorem forall_non_negative_reverse_invariant_withColumnUpdate
    {RowSchema : Schema} {In Out : Type}
    (name : ColName) {Old : Type} [finder : FindCol RowSchema name Old]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Bool)).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arr forall_non_negative_reverse_invariantLhs))
          Pipeline.nil +++ post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose arr forall_non_negative_reverse_invariantRhs))
          Pipeline.nil +++ post) x := by
  apply pipeline_eq_of_op_equiv pre post
  exact DFOp_withColumnUpdate_equiv_of_funext name
    (forall_non_negative_reverse_invariantComposeFuncEq arr)

theorem forall_non_negative_reverse_invariant_select
    {RowSchema : Schema} {In Out : Type}
    (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := name, type := Bool }]).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.consRow name
              (Expr.compose arr forall_non_negative_reverse_invariantLhs)
              Expr.nilRow))
          Pipeline.nil +++ post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.consRow name
              (Expr.compose arr forall_non_negative_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++ post) x := by
  apply pipeline_eq_of_op_equiv pre post
  exact DFOp_select_equiv_of_funext
    (forall_non_negative_reverse_invariantRowFuncEq name arr)

theorem forall_non_negative_reverse_invariant_groupBy
    {RowSchema : Schema} {In Out : Type}
    (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := name, type := Bool }] RowSchema).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow name
              (Expr.compose arr forall_non_negative_reverse_invariantLhs)
              Expr.nilRow))
          Pipeline.nil +++ post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow name
              (Expr.compose arr forall_non_negative_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++ post) x := by
  apply pipeline_eq_of_op_equiv pre post
  exact DFOp_groupBy_equiv_of_funext
    (forall_non_negative_reverse_invariantRowFuncEq name arr)

theorem forall_non_negative_reverse_invariant_dropDuplicates
    {RowSchema : Schema} {In Out : Type}
    (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow name
              (Expr.compose arr forall_non_negative_reverse_invariantLhs)
              Expr.nilRow))
          Pipeline.nil +++ post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow name
              (Expr.compose arr forall_non_negative_reverse_invariantRhs)
              Expr.nilRow))
          Pipeline.nil +++ post) x := by
  apply pipeline_eq_of_op_equiv pre post
  exact DFOp_dropDuplicates_equiv_of_funext
    (forall_non_negative_reverse_invariantRowFuncEq name arr)

theorem forall_non_negative_reverse_invariant_orderBy
    {RowSchema : Schema} {In Out : Type}
    (ascending : Bool)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arr forall_non_negative_reverse_invariantLhs)
              ascending])
          Pipeline.nil +++ post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose arr forall_non_negative_reverse_invariantRhs)
              ascending])
          Pipeline.nil +++ post) x := by
  apply pipeline_eq_of_op_equiv pre post
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  unfold forall_non_negative_reverse_invariantLhs
    forall_non_negative_reverse_invariantRhs
    forall_non_negative_reverse_invariantPred
  simp [SortKey.lexCompare, SortKey.byExpr, runExpr]
