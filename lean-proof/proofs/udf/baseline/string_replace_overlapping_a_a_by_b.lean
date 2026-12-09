import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

def string_replace_overlapping_a_a_by_bBuiltin : Expr String String :=
  Expr.replace Expr.id (Expr.lit "aa") (Expr.lit "b")

def string_replace_overlapping_a_a_by_bUdf : Expr String String :=
  Expr.udf "string_replace_overlapping_a_a_by_b"
    (fun x => some (x.replace "aa" "b"))

theorem string_replace_overlapping_a_a_by_b_funcEq (x : String) :
    runExpr string_replace_overlapping_a_a_by_bBuiltin x =
      runExpr string_replace_overlapping_a_a_by_bUdf x := by
  simp [string_replace_overlapping_a_a_by_bBuiltin,
    string_replace_overlapping_a_a_by_bUdf, runExpr]

private theorem composeEq {α : Type} (source : Expr α String) (x : α) :
    runExpr (Expr.compose source
        string_replace_overlapping_a_a_by_bBuiltin) x =
      runExpr (Expr.compose source
        string_replace_overlapping_a_a_by_bUdf) x := by
  simp [runExpr, string_replace_overlapping_a_a_by_b_funcEq]

private theorem composeContEq {α γ : Type} (source : Expr α String)
    (cont : Expr String γ) (x : α) :
    runExpr (Expr.compose
        (Expr.compose source string_replace_overlapping_a_a_by_bBuiltin)
        cont) x =
      runExpr (Expr.compose
        (Expr.compose source string_replace_overlapping_a_a_by_bUdf)
        cont) x := by
  simp [runExpr, string_replace_overlapping_a_a_by_b_funcEq]

private theorem pipeline_context_congr {In Out : Type}
    {InputKind OutputKind : DataKind}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind}
    (opEq : op ≈ opAlt) (x : In) :
    runPipeline (pre +++ Pipeline.consOp op post) x =
      runPipeline (pre +++ Pipeline.consOp opAlt post) x := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv opEq post) (runPipeline pre x)

theorem string_replace_overlapping_a_a_by_b_withColumnUpdate
    {In Out : Type} {RowSchema : Schema}
    [finder : FindCol RowSchema "a" String]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt finder.proof String)).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate "a"
            (Expr.compose (Expr.byName "a")
              string_replace_overlapping_a_a_by_bBuiltin)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate "a"
            (Expr.compose (Expr.byName "a")
              string_replace_overlapping_a_a_by_bUdf)) post) x := by
  apply pipeline_context_congr pre post
  exact DFOp_withColumnUpdate_equiv_of_funext "a"
    (composeEq (Expr.byName "a"))

theorem string_replace_overlapping_a_a_by_b_withColumnAdd
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" String] (newName : ColName)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [⟨newName, String⟩])).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd newName
            (Expr.compose (Expr.byName "a")
              string_replace_overlapping_a_a_by_bBuiltin)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd newName
            (Expr.compose (Expr.byName "a")
              string_replace_overlapping_a_a_by_bUdf)) post) x := by
  apply pipeline_context_congr pre post
  exact DFOp_withColumnAdd_equiv_of_funext newName
    (composeEq (Expr.byName "a"))

theorem string_replace_overlapping_a_a_by_b_select
    {In Out : Type} {RowSchema RowSchema' : Schema}
    [FindCol RowSchema "a" String]
    (selectOut : Expr String (Row RowSchema'))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema').toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.compose
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bBuiltin)
              selectOut)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (Expr.compose
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bUdf)
              selectOut)) post) x := by
  apply pipeline_context_congr pre post
  exact DFOp_select_equiv_of_funext
    (composeContEq (Expr.byName "a") selectOut)

private theorem orderByLexEq {RowSchema : Schema}
    [FindCol RowSchema "a" String] (ascending : Bool)
    (r1 r2 : Row RowSchema) :
    SortKey.lexCompare
        [SortKey.byExpr
          (Expr.compose (Expr.byName "a")
            string_replace_overlapping_a_a_by_bBuiltin)
          ascending] r1 r2 =
      SortKey.lexCompare
        [SortKey.byExpr
          (Expr.compose (Expr.byName "a")
            string_replace_overlapping_a_a_by_bUdf)
          ascending] r1 r2 := by
  simp [SortKey.lexCompare, SortKey.byExpr, composeEq]

theorem string_replace_overlapping_a_a_by_b_orderBy
    {In Out : Type} {RowSchema : Schema}
    [FindCol RowSchema "a" String] (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bBuiltin)
              ascending]) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bUdf)
              ascending]) post) x := by
  apply pipeline_context_congr pre post
  exact DFOp_orderBy_equiv_of_funext (orderByLexEq ascending)

theorem string_replace_overlapping_a_a_by_b_groupBy
    {In Out : Type} {RowSchema KeySchema : Schema}
    [FindCol RowSchema "a" String] [DecidableEq (Row KeySchema)]
    (keyOut : Expr String (Row KeySchema))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.grouped KeySchema RowSchema).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.compose
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bBuiltin)
              keyOut)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (Expr.compose
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bUdf)
              keyOut)) post) x := by
  apply pipeline_context_congr pre post
  exact DFOp_groupBy_equiv_of_funext
    (composeContEq (Expr.byName "a") keyOut)

theorem string_replace_overlapping_a_a_by_b_dropDuplicates
    {In Out : Type} {RowSchema KeySchema : Schema}
    [FindCol RowSchema "a" String] [DecidableEq (Row KeySchema)]
    (keyOut : Expr String (Row KeySchema))
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (x : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.compose
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bBuiltin)
              keyOut)) post) x =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.compose
              (Expr.compose (Expr.byName "a")
                string_replace_overlapping_a_a_by_bUdf)
              keyOut)) post) x := by
  apply pipeline_context_congr pre post
  exact DFOp_dropDuplicates_equiv_of_funext
    (composeContEq (Expr.byName "a") keyOut)
