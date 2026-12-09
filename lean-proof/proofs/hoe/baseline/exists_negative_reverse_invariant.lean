import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

noncomputable def exists_negative_reverse_invariantPred :
    Expr (Option Int) Bool :=
  Expr.and Expr.isNotNull
    (Expr.lt Expr.id (Expr.lit (some (0 : Int))))

noncomputable def exists_negative_reverse_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists Expr.id exists_negative_reverse_invariantPred

noncomputable def exists_negative_reverse_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists (Expr.compose Expr.id Expr.reverse)
    exists_negative_reverse_invariantPred

theorem exists_negative_reverse_invariantFuncEq :
    exists_negative_reverse_invariantLhs ≃
      exists_negative_reverse_invariantRhs := by
  intro xs
  simp [exists_negative_reverse_invariantLhs,
    exists_negative_reverse_invariantRhs,
    exists_negative_reverse_invariantPred, runExpr]

theorem exists_negative_reverse_invariant_compose_funcEq
    {ρ : Type} (arr : Expr ρ (List (Option Int))) :
    Expr.compose arr exists_negative_reverse_invariantLhs ≃
      Expr.compose arr exists_negative_reverse_invariantRhs := by
  intro input
  cases h : runExpr arr input with
  | none => simp [runExpr, h]
  | some xs => simp [runExpr, h, exists_negative_reverse_invariantFuncEq xs]

set_option linter.flexible false in
theorem exists_negative_reverse_invariant_row_funcEq
    {ρ : Type} (name : ColName)
    (arr : Expr ρ (List (Option Int))) :
    Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantLhs)
        Expr.nilRow ≃
      Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantRhs)
        Expr.nilRow := by
  intro input
  have h := exists_negative_reverse_invariant_compose_funcEq arr input
  simp [runExpr] at h ⊢
  exact congrArg (fun x => (x, ())) h

theorem runPipeline_context_equiv
    {In Out : Type} {InputKind OutputKind : DataKind}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt) (input : In) :
    runPipeline ((pre +++ Pipeline.consOp op Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp opAlt Pipeline.nil) +++ post)
        input := by
  rw [runPipeline_append, runPipeline_append]
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (runPipeline post) (opEq (runPipeline pre input))

theorem exists_negative_reverse_invariant_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    {α : Type} [finder : FindCol RowSchema name α]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Bool)).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        (Expr.compose arr exists_negative_reverse_invariantLhs))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate name
        (Expr.compose arr exists_negative_reverse_invariantRhs))
      Pipeline.nil) +++ post) input := by
  exact runPipeline_context_equiv pre post
    (DFOp_withColumnUpdate_equiv_of_funext name
      (exists_negative_reverse_invariant_compose_funcEq arr)) input

theorem exists_negative_reverse_invariant_filter
    {In Out : Type} {RowSchema : Schema}
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.filter (Expr.compose arr exists_negative_reverse_invariantLhs))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.filter (Expr.compose arr exists_negative_reverse_invariantRhs))
      Pipeline.nil) +++ post) input := by
  exact runPipeline_context_equiv pre post
    (DFOp_filter_equiv_of_funext
      (exists_negative_reverse_invariant_compose_funcEq arr)) input

theorem exists_negative_reverse_invariant_withColumnAdd
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := Bool }])).toType
        Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        (Expr.compose arr exists_negative_reverse_invariantLhs))
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.withColumnAdd name
        (Expr.compose arr exists_negative_reverse_invariantRhs))
      Pipeline.nil) +++ post) input := by
  exact runPipeline_context_equiv pre post
    (DFOp_withColumnAdd_equiv_of_funext name
      (exists_negative_reverse_invariant_compose_funcEq arr)) input

theorem exists_negative_reverse_invariant_select
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := name, type := Bool }]).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.select (Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantLhs)
        Expr.nilRow)) Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.select (Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantRhs)
        Expr.nilRow)) Pipeline.nil) +++ post) input := by
  exact runPipeline_context_equiv pre post
    (DFOp_select_equiv_of_funext
      (exists_negative_reverse_invariant_row_funcEq name arr)) input

theorem exists_negative_reverse_invariant_orderBy
    {In Out : Type} {RowSchema : Schema} (ascending : Bool)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr
          (Expr.compose arr exists_negative_reverse_invariantLhs) ascending])
      Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr
          (Expr.compose arr exists_negative_reverse_invariantRhs) ascending])
      Pipeline.nil) +++ post) input := by
  exact runPipeline_context_equiv pre post
    (DFOp_orderBy_equiv_of_funext (by
      intro r1 r2
      simp [SortKey.lexCompare, SortKey.byExpr,
        exists_negative_reverse_invariant_compose_funcEq arr r1,
        exists_negative_reverse_invariant_compose_funcEq arr r2]))
    input

theorem exists_negative_reverse_invariant_groupBy
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    [DecidableEq (Row [{ name := name, type := Bool }])]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := name, type := Bool }] RowSchema).toType
        Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.groupBy (Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantLhs)
        Expr.nilRow)) Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.groupBy (Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantRhs)
        Expr.nilRow)) Pipeline.nil) +++ post) input := by
  exact runPipeline_context_equiv pre post
    (DFOp_groupBy_equiv_of_funext
      (exists_negative_reverse_invariant_row_funcEq name arr)) input

theorem exists_negative_reverse_invariant_dropDuplicates
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    [DecidableEq (Row [{ name := name, type := Bool }])]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantLhs)
        Expr.nilRow)) Pipeline.nil) +++ post) input =
    runPipeline ((pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (Expr.consRow name
        (Expr.compose arr exists_negative_reverse_invariantRhs)
        Expr.nilRow)) Pipeline.nil) +++ post) input := by
  exact runPipeline_context_equiv pre post
    (DFOp_dropDuplicates_equiv_of_funext
      (exists_negative_reverse_invariant_row_funcEq name arr)) input

end LeanDBProof
