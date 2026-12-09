import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

noncomputable def bool_sql_and_kleene_truth_tableBuiltin : Expr Bool Bool :=
  Expr.and Expr.id Expr.id

noncomputable def bool_sql_and_kleene_truth_tableUdf : Expr Bool Bool :=
  Expr.udf "bool_sql_and_kleene_truth_table" (fun x =>
    match x with
    | false => some false
    | true => some true)

theorem bool_sql_and_kleene_truth_table_funcEq (x : Bool) :
    runExpr bool_sql_and_kleene_truth_tableBuiltin x =
      runExpr bool_sql_and_kleene_truth_tableUdf x := by
  cases x <;> rfl

theorem bool_sql_and_kleene_truth_table_compose_funcEq {α : Type}
    (e : Expr α Bool) (x : α) :
    runExpr (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin) x =
      runExpr (Expr.compose e bool_sql_and_kleene_truth_tableUdf) x := by
  cases h : runExpr e x with
  | none => simp [runExpr, h]
  | some b =>
      simpa [runExpr, h] using
        bool_sql_and_kleene_truth_table_funcEq b

theorem bool_sql_and_kleene_truth_table_project_funcEq {α β : Type}
    (e : Expr α Bool) (project : Expr Bool β) (x : α) :
    runExpr
        (Expr.compose
          (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin)
          project) x =
      runExpr
        (Expr.compose
          (Expr.compose e bool_sql_and_kleene_truth_tableUdf)
          project) x := by
  cases h : runExpr e x with
  | none => simp [runExpr, h]
  | some b =>
      cases b <;>
        simp [runExpr, h, bool_sql_and_kleene_truth_tableBuiltin,
          bool_sql_and_kleene_truth_tableUdf]

theorem bool_sql_and_kleene_truth_table_order_key_lexEq
    {RowSchema : Schema} (e : Expr (Row RowSchema) Bool)
    (ascending : Bool) (r1 r2 : Row RowSchema) :
    SortKey.lexCompare
        [SortKey.byExpr
          (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin)
          ascending] r1 r2 =
      SortKey.lexCompare
        [SortKey.byExpr
          (Expr.compose e bool_sql_and_kleene_truth_tableUdf)
          ascending] r1 r2 := by
  cases h1 : runExpr e r1 with
  | none =>
      cases h2 : runExpr e r2 with
      | none =>
          simp [SortKey.lexCompare, SortKey.byExpr, runExpr, h1, h2]
      | some b2 =>
          cases b2 <;>
            simp [SortKey.lexCompare, SortKey.byExpr, runExpr, h1, h2,
              bool_sql_and_kleene_truth_tableBuiltin,
              bool_sql_and_kleene_truth_tableUdf]
  | some b1 =>
      cases b1 <;> cases h2 : runExpr e r2 with
      | none =>
          simp [SortKey.lexCompare, SortKey.byExpr, runExpr, h1, h2,
            bool_sql_and_kleene_truth_tableBuiltin,
            bool_sql_and_kleene_truth_tableUdf]
      | some b2 =>
          cases b2 <;>
            simp [SortKey.lexCompare, SortKey.byExpr, runExpr, h1, h2,
              bool_sql_and_kleene_truth_tableBuiltin,
              bool_sql_and_kleene_truth_tableUdf]

theorem pipeline_context_of_DFOp_equiv
    {In Out : Type} {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind} (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv h post (runPipeline pre input))

theorem bool_sql_and_kleene_truth_table_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    {γ : Type} [finder : FindCol RowSchema name γ]
    (e : Expr (Row RowSchema) Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof Bool)).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (Expr.compose e bool_sql_and_kleene_truth_tableUdf))
          post) input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      (bool_sql_and_kleene_truth_table_compose_funcEq e)) pre post input

theorem bool_sql_and_kleene_truth_table_filter
    {In Out : Type} {RowSchema : Schema}
    (e : Expr (Row RowSchema) Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter
            (Expr.compose e bool_sql_and_kleene_truth_tableUdf))
          post) input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_filter_equiv_of_funext
      (bool_sql_and_kleene_truth_table_compose_funcEq e)) pre post input

theorem bool_sql_and_kleene_truth_table_withColumnAdd
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    (e : Expr (Row RowSchema) Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := name, type := Bool }])).toType
      Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin))
          post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            (Expr.compose e bool_sql_and_kleene_truth_tableUdf))
          post) input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      (bool_sql_and_kleene_truth_table_compose_funcEq e)) pre post input

theorem bool_sql_and_kleene_truth_table_select
    {In Out : Type} {RowSchema RowSchema' : Schema}
    (e : Expr (Row RowSchema) Bool) (project : Expr Bool (Row RowSchema'))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema').toType Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.compose
              (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin)
              project)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.compose
              (Expr.compose e bool_sql_and_kleene_truth_tableUdf)
              project)) post) input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (bool_sql_and_kleene_truth_table_project_funcEq e project))
    pre post input

theorem bool_sql_and_kleene_truth_table_orderBy
    {In Out : Type} {RowSchema : Schema}
    (e : Expr (Row RowSchema) Bool) (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin)
              ascending]) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose e bool_sql_and_kleene_truth_tableUdf)
              ascending]) post) input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext
      (bool_sql_and_kleene_truth_table_order_key_lexEq e ascending))
    pre post input

theorem bool_sql_and_kleene_truth_table_groupBy
    {In Out : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (e : Expr (Row RowSchema) Bool) (key : Expr Bool (Row KeySchema))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.grouped KeySchema RowSchema).toType Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.compose
              (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin)
              key)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.compose
              (Expr.compose e bool_sql_and_kleene_truth_tableUdf)
              key)) post) input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (bool_sql_and_kleene_truth_table_project_funcEq e key))
    pre post input

theorem bool_sql_and_kleene_truth_table_dropDuplicates
    {In Out : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (e : Expr (Row RowSchema) Bool) (key : Expr Bool (Row KeySchema))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.compose
              (Expr.compose e bool_sql_and_kleene_truth_tableBuiltin)
              key)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.compose
              (Expr.compose e bool_sql_and_kleene_truth_tableUdf)
              key)) post) input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (bool_sql_and_kleene_truth_table_project_funcEq e key))
    pre post input

end LeanDBProof
