import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

def array_contains_zero_reverse_invariantLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      (Expr.compose Expr.id
        (Expr.reverse : Expr (List (Option Int)) (List (Option Int))))
      (Expr.lit (some (0 : Int))))
    (Expr.lit false)

def array_contains_zero_reverse_invariantRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      (Expr.id : Expr (List (Option Int)) (List (Option Int)))
      (Expr.lit (some (0 : Int))))
    (Expr.lit false)

theorem array_contains_zero_reverse_invariant_funcEq :
    array_contains_zero_reverse_invariantLhs ≃
      array_contains_zero_reverse_invariantRhs := by
  intro xs
  simp [array_contains_zero_reverse_invariantLhs,
    array_contains_zero_reverse_invariantRhs, runExpr]

theorem array_contains_zero_reverse_invariant_lift
    {γ : Type} (arr : Expr γ (List (Option Int))) :
    Expr.compose arr array_contains_zero_reverse_invariantLhs ≃
      Expr.compose arr array_contains_zero_reverse_invariantRhs := by
  intro x
  simp only [runExpr]
  cases h : runExpr arr x with
  | none => rfl
  | some xs => exact array_contains_zero_reverse_invariant_funcEq xs

def array_contains_zero_reverse_invariantRow
    {γ : Type} (name : ColName) (e : Expr γ Bool) :
    Expr γ (Row [{ name := name, type := Bool }]) :=
  Expr.consRow name e Expr.nilRow

theorem array_contains_zero_reverse_invariant_row_lift
    {γ : Type} (name : ColName)
    (arr : Expr γ (List (Option Int))) :
    array_contains_zero_reverse_invariantRow name
        (Expr.compose arr array_contains_zero_reverse_invariantLhs) ≃
      array_contains_zero_reverse_invariantRow name
        (Expr.compose arr array_contains_zero_reverse_invariantRhs) := by
  intro x
  simp [array_contains_zero_reverse_invariantRow, runExpr]
  cases h : runExpr arr x with
  | none => rfl
  | some xs =>
      simp only [Option.bind_some]
      exact congrArg (fun y => (y, ()))
        (array_contains_zero_reverse_invariant_funcEq xs)

theorem array_contains_zero_reverse_invariant_pipeline_op
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind} (opEq : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline ((pre +++ Pipeline.consOp op Pipeline.nil) +++ post) input =
      runPipeline ((pre +++ Pipeline.consOp opAlt Pipeline.nil) +++ post)
        input := by
  repeat rw [runPipeline_append]
  exact congrArg (runPipeline post) (opEq (runPipeline pre input))

theorem array_contains_zero_reverse_invariant_withColumnUpdate
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    {δ : Type} [FindCol RowSchema name δ]
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt
        (FindCol.proof (RowSchema := RowSchema) (name := name)
          (ColType := δ)) Bool)).toType Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose arr array_contains_zero_reverse_invariantLhs))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose arr array_contains_zero_reverse_invariantRhs))
        Pipeline.nil) +++ post) input := by
  apply array_contains_zero_reverse_invariant_pipeline_op
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact array_contains_zero_reverse_invariant_lift arr

theorem array_contains_zero_reverse_invariant_filter
    {RowSchema : Schema} {In Out : Type}
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.filter
          (Expr.compose arr array_contains_zero_reverse_invariantLhs))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.filter
          (Expr.compose arr array_contains_zero_reverse_invariantRhs))
        Pipeline.nil) +++ post) input := by
  apply array_contains_zero_reverse_invariant_pipeline_op
  apply DFOp_filter_equiv_of_funext
  exact array_contains_zero_reverse_invariant_lift arr

theorem array_contains_zero_reverse_invariant_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := Bool }])).toType
      Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose arr array_contains_zero_reverse_invariantLhs))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose arr array_contains_zero_reverse_invariantRhs))
        Pipeline.nil) +++ post) input := by
  apply array_contains_zero_reverse_invariant_pipeline_op
  apply DFOp_withColumnAdd_equiv_of_funext
  exact array_contains_zero_reverse_invariant_lift arr

theorem array_contains_zero_reverse_invariant_select
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := name, type := Bool }]).toType Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.select
          (array_contains_zero_reverse_invariantRow name
            (Expr.compose arr array_contains_zero_reverse_invariantLhs)))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.select
          (array_contains_zero_reverse_invariantRow name
            (Expr.compose arr array_contains_zero_reverse_invariantRhs)))
        Pipeline.nil) +++ post) input := by
  apply array_contains_zero_reverse_invariant_pipeline_op
  apply DFOp_select_equiv_of_funext
  exact array_contains_zero_reverse_invariant_row_lift name arr

theorem array_contains_zero_reverse_invariant_orderBy
    {RowSchema : Schema} {In Out : Type} (ascending : Bool)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose arr array_contains_zero_reverse_invariantLhs)
            ascending])
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose arr array_contains_zero_reverse_invariantRhs)
            ascending])
        Pipeline.nil) +++ post) input := by
  apply array_contains_zero_reverse_invariant_pipeline_op
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  have h1 := array_contains_zero_reverse_invariant_lift arr r1
  have h2 := array_contains_zero_reverse_invariant_lift arr r2
  simp [SortKey.lexCompare, SortKey.byExpr, h1, h2]

theorem array_contains_zero_reverse_invariant_groupBy
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := name, type := Bool }] RowSchema).toType
      Out)
    (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.groupBy
          (array_contains_zero_reverse_invariantRow name
            (Expr.compose arr array_contains_zero_reverse_invariantLhs)))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.groupBy
          (array_contains_zero_reverse_invariantRow name
            (Expr.compose arr array_contains_zero_reverse_invariantRhs)))
        Pipeline.nil) +++ post) input := by
  apply array_contains_zero_reverse_invariant_pipeline_op
  apply DFOp_groupBy_equiv_of_funext
  exact array_contains_zero_reverse_invariant_row_lift name arr

theorem array_contains_zero_reverse_invariant_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (arr : Expr (Row RowSchema) (List (Option Int)))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (array_contains_zero_reverse_invariantRow name
            (Expr.compose arr array_contains_zero_reverse_invariantLhs)))
        Pipeline.nil) +++ post) input =
    runPipeline
      ((pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (array_contains_zero_reverse_invariantRow name
            (Expr.compose arr array_contains_zero_reverse_invariantRhs)))
        Pipeline.nil) +++ post) input := by
  apply array_contains_zero_reverse_invariant_pipeline_op
  apply DFOp_dropDuplicates_equiv_of_funext
  exact array_contains_zero_reverse_invariant_row_lift name arr
