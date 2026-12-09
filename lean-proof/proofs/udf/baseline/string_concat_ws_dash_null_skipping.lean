import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def string_concat_ws_dash_null_skippingBuiltin :
    Expr String String :=
  Expr.concatWs "-" (Expr.concatWs "-" Expr.id Expr.id) Expr.id

noncomputable def string_concat_ws_dash_null_skippingUdf : Expr String String :=
  Expr.udf "string_concat_ws_dash_null_skipping"
    (fun x : String => some (String.intercalate "-" [x, x, x]))

theorem string_concat_ws_dash_null_skipping_funcEq :
    ∀ x : String,
      runExpr string_concat_ws_dash_null_skippingBuiltin x =
        runExpr string_concat_ws_dash_null_skippingUdf x := by
  intro x
  simp [string_concat_ws_dash_null_skippingBuiltin,
    string_concat_ws_dash_null_skippingUdf, runExpr, String.append_assoc]

theorem string_concat_ws_dash_null_skipping_pipeline_eq_of_op_equiv
    {In Out : Type} {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  simp only [runPipeline]
  rw [opEq]

theorem string_concat_ws_dash_null_skipping_exprEq
    {α : Type} (source : Expr α String) :
    ∀ x : α,
      runExpr (Expr.compose source
        string_concat_ws_dash_null_skippingBuiltin) x =
      runExpr (Expr.compose source
        string_concat_ws_dash_null_skippingUdf) x := by
  intro x
  simp [runExpr, string_concat_ws_dash_null_skipping_funcEq]

theorem string_concat_ws_dash_null_skipping_wrappedExprEq
    {α β : Type} (source : Expr α String) (wrap : Expr String β) :
    ∀ x : α,
      runExpr (Expr.compose
        (Expr.compose source string_concat_ws_dash_null_skippingBuiltin)
        wrap) x =
      runExpr (Expr.compose
        (Expr.compose source string_concat_ws_dash_null_skippingUdf)
        wrap) x := by
  intro x
  simp [runExpr, string_concat_ws_dash_null_skipping_funcEq]

theorem string_concat_ws_dash_null_skipping_orderKeyEq
    {RowSchema : Schema} (source : Expr (Row RowSchema) String)
    (ascending : Bool) :
    ∀ r1 r2 : Row RowSchema,
      SortKey.lexCompare
        [SortKey.byExpr
          (Expr.compose source string_concat_ws_dash_null_skippingBuiltin)
          ascending]
        r1 r2 =
      SortKey.lexCompare
        [SortKey.byExpr
          (Expr.compose source string_concat_ws_dash_null_skippingUdf)
          ascending]
        r1 r2 := by
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr,
    string_concat_ws_dash_null_skipping_exprEq]

theorem string_concat_ws_dash_null_skipping_withColumnUpdate_pipeline
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    {OldType : Type} [finder : FindCol RowSchema name OldType]
    (source : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof String)).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose source string_concat_ws_dash_null_skippingBuiltin))
        post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (Expr.compose source string_concat_ws_dash_null_skippingUdf))
        post) input := by
  exact string_concat_ws_dash_null_skipping_pipeline_eq_of_op_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      (string_concat_ws_dash_null_skipping_exprEq source))
    pre post input

theorem string_concat_ws_dash_null_skipping_withColumnAdd_pipeline
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    (source : Expr (Row RowSchema) String)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [⟨name, String⟩])).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose source string_concat_ws_dash_null_skippingBuiltin))
        post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (Expr.compose source string_concat_ws_dash_null_skippingUdf))
        post) input := by
  exact string_concat_ws_dash_null_skipping_pipeline_eq_of_op_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      (string_concat_ws_dash_null_skipping_exprEq source))
    pre post input

theorem string_concat_ws_dash_null_skipping_select_pipeline
    {In Out : Type} {RowSchema OutSchema : Schema}
    (source : Expr (Row RowSchema) String)
    (wrap : Expr String (Row OutSchema))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat OutSchema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.compose
            (Expr.compose source string_concat_ws_dash_null_skippingBuiltin)
            wrap))
        post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.compose
            (Expr.compose source string_concat_ws_dash_null_skippingUdf)
            wrap))
        post) input := by
  exact string_concat_ws_dash_null_skipping_pipeline_eq_of_op_equiv
    (DFOp_select_equiv_of_funext
      (string_concat_ws_dash_null_skipping_wrappedExprEq source wrap))
    pre post input

theorem string_concat_ws_dash_null_skipping_orderBy_pipeline
    {In Out : Type} {RowSchema : Schema}
    (source : Expr (Row RowSchema) String) (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose source string_concat_ws_dash_null_skippingBuiltin)
            ascending])
        post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (Expr.compose source string_concat_ws_dash_null_skippingUdf)
            ascending])
        post) input := by
  exact string_concat_ws_dash_null_skipping_pipeline_eq_of_op_equiv
    (DFOp_orderBy_equiv_of_funext
      (string_concat_ws_dash_null_skipping_orderKeyEq source ascending))
    pre post input

theorem string_concat_ws_dash_null_skipping_groupBy_pipeline
    {In Out : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (source : Expr (Row RowSchema) String)
    (wrap : Expr String (Row KeySchema))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.grouped KeySchema RowSchema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.compose
            (Expr.compose source string_concat_ws_dash_null_skippingBuiltin)
            wrap))
        post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.compose
            (Expr.compose source string_concat_ws_dash_null_skippingUdf)
            wrap))
        post) input := by
  exact string_concat_ws_dash_null_skipping_pipeline_eq_of_op_equiv
    (DFOp_groupBy_equiv_of_funext
      (string_concat_ws_dash_null_skipping_wrappedExprEq source wrap))
    pre post input

theorem string_concat_ws_dash_null_skipping_dropDuplicates_pipeline
    {In Out : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (source : Expr (Row RowSchema) String)
    (wrap : Expr String (Row KeySchema))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.compose
            (Expr.compose source string_concat_ws_dash_null_skippingBuiltin)
            wrap))
        post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.compose
            (Expr.compose source string_concat_ws_dash_null_skippingUdf)
            wrap))
        post) input := by
  exact string_concat_ws_dash_null_skipping_pipeline_eq_of_op_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (string_concat_ws_dash_null_skipping_wrappedExprEq source wrap))
    pre post input
