import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

abbrev Nvl2RowSchema : Schema :=
  [{ name := "a", type := Option Int },
   { name := "b", type := String },
   { name := "c", type := String }]

abbrev Nvl2ResultSchema : Schema :=
  [{ name := "int_null_select_string_by_nvl2", type := String }]

def int_null_select_string_by_nvl2Builtin :
    Expr (Option Int × (String × String)) String :=
  Expr.when
    (Expr.compose Expr.fst (Expr.isNotNull : Expr (Option Int) Bool))
    (Expr.compose Expr.snd Expr.fst)
    (Expr.compose Expr.snd Expr.snd)

def int_null_select_string_by_nvl2Udf :
    Expr (Option Int × (String × String)) String :=
  Expr.udf "int_null_select_string_by_nvl2" (fun x =>
    match x.1 with
    | none => some x.2.2
    | some _ => some x.2.1)

theorem int_null_select_string_by_nvl2_funcEq (x) :
    runExpr int_null_select_string_by_nvl2Builtin x =
      runExpr int_null_select_string_by_nvl2Udf x := by
  rcases x with ⟨a, b, c⟩
  cases a <;> simp [int_null_select_string_by_nvl2Builtin,
    int_null_select_string_by_nvl2Udf, runExpr]

def int_null_select_string_by_nvl2Input :
    Expr (Row Nvl2RowSchema) (Option Int × (String × String)) :=
  Expr.pair
    (Expr.byName (RowSchema := Nvl2RowSchema) "a")
    (Expr.pair
      (Expr.byName (RowSchema := Nvl2RowSchema) "b")
      (Expr.byName (RowSchema := Nvl2RowSchema) "c"))

def int_null_select_string_by_nvl2ColumnBuiltin :
    Expr (Row Nvl2RowSchema) String :=
  Expr.compose int_null_select_string_by_nvl2Input
    int_null_select_string_by_nvl2Builtin

def int_null_select_string_by_nvl2ColumnUdf :
    Expr (Row Nvl2RowSchema) String :=
  Expr.compose int_null_select_string_by_nvl2Input
    int_null_select_string_by_nvl2Udf

theorem int_null_select_string_by_nvl2_columnFuncEq (row) :
    runExpr int_null_select_string_by_nvl2ColumnBuiltin row =
      runExpr int_null_select_string_by_nvl2ColumnUdf row := by
  simp [int_null_select_string_by_nvl2ColumnBuiltin,
    int_null_select_string_by_nvl2ColumnUdf,
    int_null_select_string_by_nvl2_funcEq, runExpr]

def int_null_select_string_by_nvl2SelectBuiltin :
    Expr (Row Nvl2RowSchema) (Row Nvl2ResultSchema) :=
  Expr.consRow "int_null_select_string_by_nvl2"
    int_null_select_string_by_nvl2ColumnBuiltin Expr.nilRow

def int_null_select_string_by_nvl2SelectUdf :
    Expr (Row Nvl2RowSchema) (Row Nvl2ResultSchema) :=
  Expr.consRow "int_null_select_string_by_nvl2"
    int_null_select_string_by_nvl2ColumnUdf Expr.nilRow

theorem int_null_select_string_by_nvl2_selectFuncEq (row) :
    runExpr int_null_select_string_by_nvl2SelectBuiltin row =
      runExpr int_null_select_string_by_nvl2SelectUdf row := by
  simp [int_null_select_string_by_nvl2SelectBuiltin,
    int_null_select_string_by_nvl2SelectUdf,
    int_null_select_string_by_nvl2_columnFuncEq, runExpr]

noncomputable def int_null_select_string_by_nvl2OrderKeysBuiltin :
    List (SortKey Nvl2RowSchema) :=
  [SortKey.byExpr int_null_select_string_by_nvl2ColumnBuiltin true]

noncomputable def int_null_select_string_by_nvl2OrderKeysUdf :
    List (SortKey Nvl2RowSchema) :=
  [SortKey.byExpr int_null_select_string_by_nvl2ColumnUdf true]

theorem int_null_select_string_by_nvl2_orderLexEq (r1 r2) :
    SortKey.lexCompare int_null_select_string_by_nvl2OrderKeysBuiltin r1 r2 =
      SortKey.lexCompare int_null_select_string_by_nvl2OrderKeysUdf r1 r2 := by
  simp [int_null_select_string_by_nvl2OrderKeysBuiltin,
    int_null_select_string_by_nvl2OrderKeysUdf, SortKey.lexCompare,
    SortKey.byExpr, int_null_select_string_by_nvl2_columnFuncEq]

theorem pipeline_context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (fun data => runPipeline post data)
    (h (runPipeline pre input))

theorem int_null_select_string_by_nvl2_withColumnUpdate_pipeline
    (name : ColName) {α In Out : Type}
    [finder : FindCol Nvl2RowSchema name α]
    (pre : Pipeline In (Database Nvl2RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof String)) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            int_null_select_string_by_nvl2ColumnBuiltin) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            int_null_select_string_by_nvl2ColumnUdf) post)
        input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      int_null_select_string_by_nvl2_columnFuncEq)
    pre post input

theorem int_null_select_string_by_nvl2_withColumnAdd_pipeline
    (name : ColName) {In Out : Type}
    (pre : Pipeline In (Database Nvl2RowSchema))
    (post : Pipeline
      (Database (Nvl2RowSchema ⊕ [{ name := name, type := String }])) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            int_null_select_string_by_nvl2ColumnBuiltin) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd name
            int_null_select_string_by_nvl2ColumnUdf) post)
        input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      int_null_select_string_by_nvl2_columnFuncEq)
    pre post input

theorem int_null_select_string_by_nvl2_select_pipeline
    {In Out : Type}
    (pre : Pipeline In (Database Nvl2RowSchema))
    (post : Pipeline (Database Nvl2ResultSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select int_null_select_string_by_nvl2SelectBuiltin) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select int_null_select_string_by_nvl2SelectUdf) post)
        input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      int_null_select_string_by_nvl2_selectFuncEq)
    pre post input

theorem int_null_select_string_by_nvl2_orderBy_pipeline
    {In Out : Type}
    (pre : Pipeline In (Database Nvl2RowSchema))
    (post : Pipeline (Database Nvl2RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy int_null_select_string_by_nvl2OrderKeysBuiltin) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy int_null_select_string_by_nvl2OrderKeysUdf) post)
        input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext
      int_null_select_string_by_nvl2_orderLexEq)
    pre post input

theorem int_null_select_string_by_nvl2_groupBy_pipeline
    {In Out : Type} [DecidableEq (Row Nvl2ResultSchema)]
    (pre : Pipeline In (Database Nvl2RowSchema))
    (post : Pipeline
      ((DataKind.grouped Nvl2ResultSchema Nvl2RowSchema).toType) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy int_null_select_string_by_nvl2SelectBuiltin) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy int_null_select_string_by_nvl2SelectUdf) post)
        input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      int_null_select_string_by_nvl2_selectFuncEq)
    pre post input

theorem int_null_select_string_by_nvl2_dropDuplicates_pipeline
    {In Out : Type} [DecidableEq (Row Nvl2ResultSchema)]
    (pre : Pipeline In (Database Nvl2RowSchema))
    (post : Pipeline (Database Nvl2RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates int_null_select_string_by_nvl2SelectBuiltin) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates int_null_select_string_by_nvl2SelectUdf) post)
        input := by
  exact pipeline_context_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      int_null_select_string_by_nvl2_selectFuncEq)
    pre post input

end LeanDBProof
