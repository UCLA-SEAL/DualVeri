import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def string_array_join_pipe_null_replacementBuiltin :
    Expr String String :=
  Expr.arrayJoin (Expr.arrayRepeat Expr.id (Expr.lit (3 : ℤ))) "|"
    (some "<NULL>")

noncomputable def string_array_join_pipe_null_replacementUdf :
    Expr String String :=
  Expr.udf "string_array_join_pipe_null_replacement"
    (fun x => some (String.intercalate "|" [x, x, x]))

theorem string_array_join_pipe_null_replacement_funcEq :
    ∀ x,
      runExpr string_array_join_pipe_null_replacementBuiltin x =
        runExpr string_array_join_pipe_null_replacementUdf x := by
  intro x
  unfold string_array_join_pipe_null_replacementBuiltin
  unfold string_array_join_pipe_null_replacementUdf
  simp [runExpr]

theorem string_array_join_pipe_null_replacement_composeEq
    {α : Type} (e : Expr α String) :
    ∀ x,
      runExpr (Expr.compose e string_array_join_pipe_null_replacementBuiltin) x =
        runExpr (Expr.compose e string_array_join_pipe_null_replacementUdf) x := by
  intro x
  unfold runExpr
  cases h : runExpr e x with
  | none => rfl
  | some s =>
      exact string_array_join_pipe_null_replacement_funcEq s

theorem pipeline_swap_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt post) x := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (runPipeline post) (h (runPipeline pre x))

theorem string_array_join_pipe_null_replacement_withColumnUpdate
    {RowSchema : Schema} {In Out γ : Type} (name : ColName)
    [finder : FindCol RowSchema name γ]
    (source : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof String)).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose source
              string_array_join_pipe_null_replacementBuiltin)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose source
              string_array_join_pipe_null_replacementUdf)) post) x := by
  apply pipeline_swap_of_DFOp_equiv
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact string_array_join_pipe_null_replacement_composeEq source

theorem string_array_join_pipe_null_replacement_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    (source : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [⟨name, String⟩])).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose source
              string_array_join_pipe_null_replacementBuiltin)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose source
              string_array_join_pipe_null_replacementUdf)) post) x := by
  apply pipeline_swap_of_DFOp_equiv
  apply DFOp_withColumnAdd_equiv_of_funext
  exact string_array_join_pipe_null_replacement_composeEq source

theorem string_array_join_pipe_null_replacement_select
    {RowSchema RowSchema' : Schema} {In Out : Type}
    {expr exprAlt : Expr (Row RowSchema) (Row RowSchema')}
    (h : ∀ row, runExpr expr row = runExpr exprAlt row)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema').toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.select expr) post) x =
      runPipeline (pre +++ Pipeline.consOp (DFOp.select exprAlt) post) x := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_select_equiv_of_funext h

theorem string_array_join_pipe_null_replacement_orderBy
    {RowSchema : Schema} {In Out : Type}
    {keys keysAlt : List (SortKey RowSchema)}
    (h : ∀ r1 r2, SortKey.lexCompare keys r1 r2 =
      SortKey.lexCompare keysAlt r1 r2)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.orderBy keys) post) x =
      runPipeline (pre +++ Pipeline.consOp (DFOp.orderBy keysAlt) post) x := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_orderBy_equiv_of_funext h

theorem string_array_join_pipe_null_replacement_groupBy
    {RowSchema KeySchema : Schema} {In Out : Type}
    [DecidableEq (Row KeySchema)]
    {expr exprAlt : Expr (Row RowSchema) (Row KeySchema)}
    (h : ∀ row, runExpr expr row = runExpr exprAlt row)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.grouped KeySchema RowSchema).toType Out)
    (x : In) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.groupBy expr) post) x =
      runPipeline (pre +++ Pipeline.consOp (DFOp.groupBy exprAlt) post) x := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_groupBy_equiv_of_funext h

theorem string_array_join_pipe_null_replacement_dropDuplicates
    {RowSchema KeySchema : Schema} {In Out : Type}
    [DecidableEq (Row KeySchema)]
    {expr exprAlt : Expr (Row RowSchema) (Row KeySchema)}
    (h : ∀ row, runExpr expr row = runExpr exprAlt row)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (x : In) :
    runPipeline (pre +++ Pipeline.consOp (DFOp.dropDuplicates expr) post) x =
      runPipeline
        (pre +++ Pipeline.consOp (DFOp.dropDuplicates exprAlt) post) x := by
  apply pipeline_swap_of_DFOp_equiv
  exact DFOp_dropDuplicates_equiv_of_funext h
