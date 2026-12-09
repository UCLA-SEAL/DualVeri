import LeanDBProof.Lemma

set_option linter.style.whitespace false
set_option linter.unusedSimpArgs false

open LeanDBProof

namespace LeanDBProof

noncomputable def exists_negative_flatten_double_repeat_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists
    (Expr.compose
      (Expr.arrayCompact
        (Expr.transform
          (Expr.id : Expr (List (Option Int)) (List (Option Int)))
          (Expr.arrayCompact
            (Expr.arrayRepeat
              (Expr.id : Expr (Option Int) (Option Int))
              (Expr.lit (2 : Int) : Expr (Option Int) Int)))))
      (Expr.flatten : Expr (List (List (Option Int))) (List (Option Int))))
    (Expr.lt
      (Expr.id : Expr (Option Int) (Option Int))
      (Expr.lit (some (0 : Int)) : Expr (Option Int) (Option Int)))

noncomputable def exists_negative_flatten_double_repeat_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists
    (Expr.id : Expr (List (Option Int)) (List (Option Int)))
    (Expr.lt
      (Expr.id : Expr (Option Int) (Option Int))
      (Expr.lit (some (0 : Int)) : Expr (Option Int) (Option Int)))

theorem exists_negative_flatten_double_repeat_invariantFuncEq :
    exists_negative_flatten_double_repeat_invariantLhs ≃
      exists_negative_flatten_double_repeat_invariantRhs := by
  intro xs
  induction xs with
  | nil =>
      simp [exists_negative_flatten_double_repeat_invariantLhs,
        exists_negative_flatten_double_repeat_invariantRhs, runExpr]
  | cons x xs ih =>
      simp [exists_negative_flatten_double_repeat_invariantLhs,
        exists_negative_flatten_double_repeat_invariantRhs, runExpr] at ih ⊢
      cases compare x (some (0 : Int)) == Ordering.lt <;> simp [ih]

theorem exists_negative_flatten_double_repeat_invariantComposedFuncEq
    {ρ : Type} (arr : Expr ρ (List (Option Int))) :
    Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs ≃
      Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs := by
  intro input
  simp only [runExpr]
  cases h : runExpr arr input with
  | none => simp [h]
  | some xs =>
      simp [h, exists_negative_flatten_double_repeat_invariantFuncEq xs]

theorem exists_negative_flatten_double_repeat_invariantRowFuncEq
    {RowSchema : Schema} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int))) :
    (Expr.consRow name
      (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
      (Expr.nilRow : Expr (Row RowSchema) (Row []))) ≃
    (Expr.consRow name
      (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
      (Expr.nilRow : Expr (Row RowSchema) (Row []))) := by
  intro row
  simp only [runExpr]
  cases h : runExpr arr row with
  | none => simp [h]
  | some xs =>
      simp [h, exists_negative_flatten_double_repeat_invariantFuncEq xs]

theorem context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt)
    {In : Type} (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv opEq post) (runPipeline pre input)

theorem exists_negative_flatten_double_repeat_invariant_filter
    {RowSchema : Schema} {Out : Type}
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline (Database RowSchema) (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : Database RowSchema) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.filter
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)) post)
        input =
      runPipeline (pre +++ Pipeline.consOp (DFOp.filter
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)) post)
        input := by
  have hOp : DFOp.filter
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs) ≈
      DFOp.filter
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs) := by
    apply DFOp_filter_equiv_of_funext
    exact exists_negative_flatten_double_repeat_invariantComposedFuncEq arr
  exact context_of_DFOp_equiv hOp pre post input

theorem exists_negative_flatten_double_repeat_invariant_withColumnAdd
    {RowSchema : Schema} {Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline (Database RowSchema) (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := name, type := Bool }])) Out)
    (input : Database RowSchema) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnAdd name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)) post)
        input =
      runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnAdd name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)) post)
        input := by
  have hOp : DFOp.withColumnAdd name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs) ≈
      DFOp.withColumnAdd name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs) := by
    apply DFOp_withColumnAdd_equiv_of_funext
    exact exists_negative_flatten_double_repeat_invariantComposedFuncEq arr
  exact context_of_DFOp_equiv hOp pre post input

theorem exists_negative_flatten_double_repeat_invariant_withColumnUpdate
    {RowSchema : Schema} {Out : Type} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline (Database RowSchema) (Database RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof Bool)) Out)
    (input : Database RowSchema) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnUpdate name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)) post)
        input =
      runPipeline (pre +++ Pipeline.consOp (DFOp.withColumnUpdate name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)) post)
        input := by
  have hOp : DFOp.withColumnUpdate name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs) ≈
      DFOp.withColumnUpdate name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs) := by
    apply DFOp_withColumnUpdate_equiv_of_funext
    exact exists_negative_flatten_double_repeat_invariantComposedFuncEq arr
  exact context_of_DFOp_equiv hOp pre post input

theorem exists_negative_flatten_double_repeat_invariant_select
    {RowSchema : Schema} {Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline (Database RowSchema) (Database RowSchema))
    (post : Pipeline (Database [{ name := name, type := Bool }]) Out)
    (input : Database RowSchema) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.select (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row [])))) post) input =
      runPipeline (pre +++ Pipeline.consOp (DFOp.select (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row [])))) post) input := by
  have hOp : DFOp.select (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row []))) ≈
      DFOp.select (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row []))) := by
    apply DFOp_select_equiv_of_funext
    exact exists_negative_flatten_double_repeat_invariantRowFuncEq name arr
  exact context_of_DFOp_equiv hOp pre post input

theorem exists_negative_flatten_double_repeat_invariant_groupBy
    {RowSchema : Schema} {Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    [DecidableEq (Row [{ name := name, type := Bool }])]
    (pre : Pipeline (Database RowSchema) (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase [{ name := name, type := Bool }] RowSchema) Out)
    (input : Database RowSchema) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.groupBy (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row [])))) post) input =
      runPipeline (pre +++ Pipeline.consOp (DFOp.groupBy (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row [])))) post) input := by
  have hOp : DFOp.groupBy (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row []))) ≈
      DFOp.groupBy (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row []))) := by
    apply DFOp_groupBy_equiv_of_funext
    exact exists_negative_flatten_double_repeat_invariantRowFuncEq name arr
  exact context_of_DFOp_equiv hOp pre post input

theorem exists_negative_flatten_double_repeat_invariant_dropDuplicates
    {RowSchema : Schema} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    [DecidableEq (Row [{ name := name, type := Bool }])]
    {Out : Type} (pre : Pipeline (Database RowSchema) (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : Database RowSchema) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.dropDuplicates (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row [])))) post) input =
      runPipeline (pre +++ Pipeline.consOp (DFOp.dropDuplicates (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row [])))) post) input := by
  have hOp : DFOp.dropDuplicates (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row []))) ≈
      DFOp.dropDuplicates (Expr.consRow name
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        (Expr.nilRow : Expr (Row RowSchema) (Row []))) := by
    apply DFOp_dropDuplicates_equiv_of_funext
    exact exists_negative_flatten_double_repeat_invariantRowFuncEq name arr
  exact context_of_DFOp_equiv hOp pre post input

theorem exists_negative_flatten_double_repeat_invariant_orderBy
    {RowSchema : Schema} (ascending : Bool)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    {Out : Type} (pre : Pipeline (Database RowSchema) (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : Database RowSchema) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.orderBy [SortKey.byExpr
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        ascending]) post) input =
      runPipeline (pre +++ Pipeline.consOp (DFOp.orderBy [SortKey.byExpr
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        ascending]) post) input := by
  have hLex : ∀ r1 r2 : Row RowSchema,
      SortKey.lexCompare [SortKey.byExpr
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        ascending] r1 r2 =
      SortKey.lexCompare [SortKey.byExpr
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        ascending] r1 r2 := by
    intro r1 r2
    simp [SortKey.lexCompare, SortKey.byExpr,
      exists_negative_flatten_double_repeat_invariantComposedFuncEq arr r1,
      exists_negative_flatten_double_repeat_invariantComposedFuncEq arr r2]
  have hOp : DFOp.orderBy [SortKey.byExpr
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantLhs)
        ascending] ≈
      DFOp.orderBy [SortKey.byExpr
        (Expr.compose arr exists_negative_flatten_double_repeat_invariantRhs)
        ascending] := by
    apply DFOp_orderBy_equiv_of_funext
    exact hLex
  exact context_of_DFOp_equiv hOp pre post input

end LeanDBProof