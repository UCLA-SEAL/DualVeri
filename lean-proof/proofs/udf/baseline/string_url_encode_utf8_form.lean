import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

def string_url_encode_utf8_formBuiltin : Expr String String :=
  Expr.urlEncode

def string_url_encode_utf8_formQuotePlus (x : String) : String :=
  x.urlEncode

def string_url_encode_utf8_formUdf : Expr String String :=
  Expr.udf "string_url_encode_utf8_form"
    (fun x => some (string_url_encode_utf8_formQuotePlus x))

theorem string_url_encode_utf8_form_funcEq (x : String) :
    runExpr string_url_encode_utf8_formBuiltin x =
      runExpr string_url_encode_utf8_formUdf x := by
  rfl

def string_url_encode_utf8_formBuiltinOn {ρ : Type}
    (e : Expr ρ String) : Expr ρ String :=
  Expr.compose e string_url_encode_utf8_formBuiltin

def string_url_encode_utf8_formUdfOn {ρ : Type}
    (e : Expr ρ String) : Expr ρ String :=
  Expr.compose e string_url_encode_utf8_formUdf

theorem string_url_encode_utf8_form_on_funcEq {ρ : Type}
    (e : Expr ρ String) (x : ρ) :
    runExpr (string_url_encode_utf8_formBuiltinOn e) x =
      runExpr (string_url_encode_utf8_formUdfOn e) x := by
  unfold string_url_encode_utf8_formBuiltinOn string_url_encode_utf8_formUdfOn
  unfold string_url_encode_utf8_formBuiltin string_url_encode_utf8_formUdf
  simp [runExpr, string_url_encode_utf8_formQuotePlus]

theorem string_url_encode_utf8_form_after_funcEq {ρ γ : Type}
    (e : Expr ρ String) (after : Expr String γ) (x : ρ) :
    runExpr (Expr.compose (string_url_encode_utf8_formBuiltinOn e) after) x =
      runExpr (Expr.compose (string_url_encode_utf8_formUdfOn e) after) x := by
  unfold string_url_encode_utf8_formBuiltinOn string_url_encode_utf8_formUdfOn
  unfold string_url_encode_utf8_formBuiltin string_url_encode_utf8_formUdf
  simp [runExpr, string_url_encode_utf8_formQuotePlus]

def string_url_encode_utf8_formBuiltinColumn {RowSchema : Schema}
    [FindCol RowSchema "a" String] : Expr (Row RowSchema) String :=
  string_url_encode_utf8_formBuiltinOn
    (Expr.col (FindCol.proof (RowSchema := RowSchema) (name := "a")
      (ColType := String)))

def string_url_encode_utf8_formUdfColumn {RowSchema : Schema}
    [FindCol RowSchema "a" String] : Expr (Row RowSchema) String :=
  string_url_encode_utf8_formUdfOn
    (Expr.col (FindCol.proof (RowSchema := RowSchema) (name := "a")
      (ColType := String)))

theorem string_url_encode_utf8_form_column_funcEq {RowSchema : Schema}
    [FindCol RowSchema "a" String] (row : Row RowSchema) :
    runExpr (string_url_encode_utf8_formBuiltinColumn) row =
      runExpr (string_url_encode_utf8_formUdfColumn) row := by
  exact string_url_encode_utf8_form_on_funcEq
    (Expr.col (FindCol.proof (RowSchema := RowSchema) (name := "a")
      (ColType := String))) row

def string_url_encode_utf8_formBuiltinThen {RowSchema : Schema}
    [FindCol RowSchema "a" String] {γ : Type}
    (after : Expr String γ) : Expr (Row RowSchema) γ :=
  Expr.compose string_url_encode_utf8_formBuiltinColumn after

def string_url_encode_utf8_formUdfThen {RowSchema : Schema}
    [FindCol RowSchema "a" String] {γ : Type}
    (after : Expr String γ) : Expr (Row RowSchema) γ :=
  Expr.compose string_url_encode_utf8_formUdfColumn after

theorem string_url_encode_utf8_form_then_funcEq {RowSchema : Schema}
    [FindCol RowSchema "a" String] {γ : Type}
    (after : Expr String γ) (row : Row RowSchema) :
    runExpr (string_url_encode_utf8_formBuiltinThen after) row =
      runExpr (string_url_encode_utf8_formUdfThen after) row := by
  exact string_url_encode_utf8_form_after_funcEq
    (Expr.col (FindCol.proof (RowSchema := RowSchema) (name := "a")
      (ColType := String))) after row

theorem runPipeline_context_of_DFOp_equiv
    {InputKind OutputKind : DataKind} {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) {In Out : Type}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact congrArg (fun y => runPipeline post y) (h (runPipeline pre input))

theorem string_url_encode_utf8_form_withColumnUpdate
    {RowSchema : Schema} [FindCol RowSchema "a" String] {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt
        (FindCol.proof (RowSchema := RowSchema) (name := "a")
          (ColType := String)) String)) Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate "a" string_url_encode_utf8_formBuiltinColumn)
      post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate "a" string_url_encode_utf8_formUdfColumn)
      post) input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext "a"
      (fun row => string_url_encode_utf8_form_column_funcEq row))
    pre post input

theorem string_url_encode_utf8_form_withColumnAdd
    {RowSchema : Schema} [FindCol RowSchema "a" String]
    (newName : ColName) {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := newName, type := String }])) Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName string_url_encode_utf8_formBuiltinColumn)
      post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd newName string_url_encode_utf8_formUdfColumn)
      post) input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext newName
      (fun row => string_url_encode_utf8_form_column_funcEq row))
    pre post input

theorem string_url_encode_utf8_form_select
    {RowSchema OutSchema : Schema} [FindCol RowSchema "a" String]
    (after : Expr String (Row OutSchema)) {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database OutSchema) Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (string_url_encode_utf8_formBuiltinThen after)) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (string_url_encode_utf8_formUdfThen after)) post) input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (fun row => string_url_encode_utf8_form_then_funcEq after row))
    pre post input

theorem string_url_encode_utf8_form_groupBy
    {RowSchema KeySchema : Schema} [FindCol RowSchema "a" String]
    [DecidableEq (Row KeySchema)]
    (after : Expr String (Row KeySchema)) {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (GroupedDatabase KeySchema RowSchema) Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (string_url_encode_utf8_formBuiltinThen after)) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (string_url_encode_utf8_formUdfThen after)) post) input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (fun row => string_url_encode_utf8_form_then_funcEq after row))
    pre post input

theorem string_url_encode_utf8_form_orderBy
    {RowSchema : Schema} [FindCol RowSchema "a" String]
    (ascending : Bool) {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr string_url_encode_utf8_formBuiltinColumn ascending])
      post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy
        [SortKey.byExpr string_url_encode_utf8_formUdfColumn ascending])
      post) input := by
  rw [runPipeline_append, runPipeline_append]
  apply congrArg (fun y => runPipeline post y)
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  unfold SortKey.lexCompare SortKey.byExpr
  simp [string_url_encode_utf8_form_column_funcEq r1,
    string_url_encode_utf8_form_column_funcEq r2]

theorem string_url_encode_utf8_form_dropDuplicates
    {RowSchema KeySchema : Schema} [FindCol RowSchema "a" String]
    [DecidableEq (Row KeySchema)]
    (after : Expr String (Row KeySchema)) {In Out : Type}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (string_url_encode_utf8_formBuiltinThen after))
      post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (string_url_encode_utf8_formUdfThen after))
      post) input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (fun row => string_url_encode_utf8_form_then_funcEq after row))
    pre post input

end LeanDBProof
