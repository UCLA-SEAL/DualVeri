import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

lemma any_isNone_eq_any_eq_none (xs : List (Option Int)) :
    (xs.any fun x => x.isNone) =
      xs.any (fun x => decide (x = none)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases x <;> simp [ih]

noncomputable def exists_null_vs_array_contains_is_null_transformLhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.exists Expr.id Expr.isNull)
    (Expr.lit false)

noncomputable def exists_null_vs_array_contains_is_null_transformRhs :
    Expr (List (Option Int)) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      (Expr.transform Expr.id Expr.isNull)
      (Expr.lit true))
    (Expr.lit false)

theorem exists_null_vs_array_contains_is_null_transform_funcEq :
    exists_null_vs_array_contains_is_null_transformLhs ≃
      exists_null_vs_array_contains_is_null_transformRhs := by
  intro xs
  unfold exists_null_vs_array_contains_is_null_transformLhs
  unfold exists_null_vs_array_contains_is_null_transformRhs
  simp [runExpr, Function.comp_def, any_isNone_eq_any_eq_none]

noncomputable def exists_null_vs_array_contains_is_null_transformRowLhs
    {RowSchema : Schema}
    [FindCol RowSchema "arr" (List (Option Int))] :
    Expr (Row RowSchema) Bool :=
  Expr.compose
    (Expr.byName (RowSchema := RowSchema) "arr")
    exists_null_vs_array_contains_is_null_transformLhs

noncomputable def exists_null_vs_array_contains_is_null_transformRowRhs
    {RowSchema : Schema}
    [FindCol RowSchema "arr" (List (Option Int))] :
    Expr (Row RowSchema) Bool :=
  Expr.compose
    (Expr.byName (RowSchema := RowSchema) "arr")
    exists_null_vs_array_contains_is_null_transformRhs

theorem exists_null_vs_array_contains_is_null_transform_rowFuncEq
    {RowSchema : Schema}
    [inst : FindCol RowSchema "arr" (List (Option Int))] :
    (@exists_null_vs_array_contains_is_null_transformRowLhs RowSchema inst) ≃
      (@exists_null_vs_array_contains_is_null_transformRowRhs
        RowSchema inst) := by
  intro row
  simp [exists_null_vs_array_contains_is_null_transformRowLhs,
    exists_null_vs_array_contains_is_null_transformRowRhs, runExpr]
  cases h : runExpr (Expr.byName (RowSchema := RowSchema) "arr") row with
  | none => rfl
  | some xs =>
      simpa [h] using
        (exists_null_vs_array_contains_is_null_transform_funcEq xs)

noncomputable def exists_null_vs_array_contains_is_null_transformKeyLhs
    {RowSchema : Schema} (name : ColName)
    [inst : FindCol RowSchema "arr" (List (Option Int))] :
    Expr (Row RowSchema) (Row [⟨name, Bool⟩]) :=
  Expr.consRow name
    (@exists_null_vs_array_contains_is_null_transformRowLhs RowSchema inst)
    Expr.nilRow

noncomputable def exists_null_vs_array_contains_is_null_transformKeyRhs
    {RowSchema : Schema} (name : ColName)
    [inst : FindCol RowSchema "arr" (List (Option Int))] :
    Expr (Row RowSchema) (Row [⟨name, Bool⟩]) :=
  Expr.consRow name
    (@exists_null_vs_array_contains_is_null_transformRowRhs RowSchema inst)
    Expr.nilRow

theorem exists_null_vs_array_contains_is_null_transform_keyFuncEq
    {RowSchema : Schema} (name : ColName)
    [inst : FindCol RowSchema "arr" (List (Option Int))] :
    (@exists_null_vs_array_contains_is_null_transformKeyLhs
      RowSchema name inst) ≃
      (@exists_null_vs_array_contains_is_null_transformKeyRhs
        RowSchema name inst) := by
  intro row
  simp [exists_null_vs_array_contains_is_null_transformKeyLhs,
    exists_null_vs_array_contains_is_null_transformKeyRhs, runExpr]
  exact congrArg (fun value => (value, ()))
    (@exists_null_vs_array_contains_is_null_transform_rowFuncEq
      RowSchema inst row)

theorem pipeline_context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    (opEq : op ≈ opAlt) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (fun data => runPipeline post data)
    (opEq (runPipeline pre input))

theorem exists_null_vs_array_contains_is_null_transform_withColumnUpdate
    {RowSchema : Schema} {In Out TargetType : Type} (name : ColName)
    [target : FindCol RowSchema name TargetType]
    [inst : FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt target.proof Bool)).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (@exists_null_vs_array_contains_is_null_transformRowLhs
              RowSchema inst))
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (@exists_null_vs_array_contains_is_null_transformRowRhs
              RowSchema inst))
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv
  exact DFOp_withColumnUpdate_equiv_of_funext name
    (@exists_null_vs_array_contains_is_null_transform_rowFuncEq
      RowSchema inst)

theorem exists_null_vs_array_contains_is_null_transform_filter
    {RowSchema : Schema} {In Out : Type}
    [inst : FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (@exists_null_vs_array_contains_is_null_transformRowLhs
              RowSchema inst))
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (@exists_null_vs_array_contains_is_null_transformRowRhs
              RowSchema inst))
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv
  exact DFOp_filter_equiv_of_funext
    (@exists_null_vs_array_contains_is_null_transform_rowFuncEq
      RowSchema inst)

theorem exists_null_vs_array_contains_is_null_transform_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [inst : FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [⟨name, Bool⟩])).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (@exists_null_vs_array_contains_is_null_transformRowLhs
              RowSchema inst))
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (@exists_null_vs_array_contains_is_null_transformRowRhs
              RowSchema inst))
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv
  exact DFOp_withColumnAdd_equiv_of_funext name
    (@exists_null_vs_array_contains_is_null_transform_rowFuncEq
      RowSchema inst)

theorem exists_null_vs_array_contains_is_null_transform_select
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [inst : FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [⟨name, Bool⟩]).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (@exists_null_vs_array_contains_is_null_transformKeyLhs
              RowSchema name inst))
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (@exists_null_vs_array_contains_is_null_transformKeyRhs
              RowSchema name inst))
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv
  exact DFOp_select_equiv_of_funext
    (@exists_null_vs_array_contains_is_null_transform_keyFuncEq
      RowSchema name inst)

theorem exists_null_vs_array_contains_is_null_transform_orderBy
    {RowSchema : Schema} {In Out : Type}
    [inst : FindCol RowSchema "arr" (List (Option Int))]
    (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (@exists_null_vs_array_contains_is_null_transformRowLhs
                RowSchema inst)
              ascending])
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (@exists_null_vs_array_contains_is_null_transformRowRhs
                RowSchema inst)
              ascending])
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  have h1 :=
    (@exists_null_vs_array_contains_is_null_transform_rowFuncEq
      RowSchema inst r1)
  have h2 :=
    (@exists_null_vs_array_contains_is_null_transform_rowFuncEq
      RowSchema inst r2)
  simp [SortKey.lexCompare, SortKey.byExpr, h1, h2]

theorem exists_null_vs_array_contains_is_null_transform_groupBy
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [inst : FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [⟨name, Bool⟩] RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (@exists_null_vs_array_contains_is_null_transformKeyLhs
              RowSchema name inst))
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (@exists_null_vs_array_contains_is_null_transformKeyRhs
              RowSchema name inst))
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv
  exact DFOp_groupBy_equiv_of_funext
    (@exists_null_vs_array_contains_is_null_transform_keyFuncEq
      RowSchema name inst)

theorem exists_null_vs_array_contains_is_null_transform_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [inst : FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (@exists_null_vs_array_contains_is_null_transformKeyLhs
              RowSchema name inst))
          post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (@exists_null_vs_array_contains_is_null_transformKeyRhs
              RowSchema name inst))
          post)
        input := by
  apply pipeline_context_of_DFOp_equiv
  exact DFOp_dropDuplicates_equiv_of_funext
    (@exists_null_vs_array_contains_is_null_transform_keyFuncEq
      RowSchema name inst)

end LeanDBProof
