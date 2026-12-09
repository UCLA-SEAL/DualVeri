import LeanDBProof.Lemma

open LeanDBProof

namespace LeanDBProof

def string_utf8_base64Builtin : Expr String String :=
  Expr.compose (Expr.cast : Expr String ByteArray) Expr.base64

def string_utf8_base64Udf : Expr String String :=
  Expr.udf "string_utf8_base64" (fun x =>
    some (base64EncodeBytes x.toByteArray.toList))

theorem string_utf8_base64_funcEq (x : String) :
    runExpr string_utf8_base64Builtin x =
      runExpr string_utf8_base64Udf x := by
  simp [string_utf8_base64Builtin, string_utf8_base64Udf, runExpr]
  rfl

def string_utf8_base64BuiltinOnCol {S : Schema} [FindCol S "a" String] :
    Expr (Row S) String :=
  Expr.compose (Expr.byName "a") string_utf8_base64Builtin

def string_utf8_base64UdfOnCol {S : Schema} [FindCol S "a" String] :
    Expr (Row S) String :=
  Expr.compose (Expr.byName "a") string_utf8_base64Udf

theorem string_utf8_base64_col_funcEq {S : Schema} [FindCol S "a" String]
    (row : Row S) :
    runExpr (string_utf8_base64BuiltinOnCol : Expr (Row S) String) row =
      runExpr (string_utf8_base64UdfOnCol : Expr (Row S) String) row := by
  simp [string_utf8_base64BuiltinOnCol, string_utf8_base64UdfOnCol,
    runExpr, string_utf8_base64_funcEq]

theorem runPipeline_swap_op_context {In Out : Type}
    {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    (opEq : op ≈ opAlt) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  change runPipeline post (runDFOp op (runPipeline pre input)) =
    runPipeline post (runDFOp opAlt (runPipeline pre input))
  rw [opEq]

abbrev string_utf8_base64SelectSchema : Schema :=
  [{ name := "string_utf8_base64", type := String }]

def string_utf8_base64BuiltinRow {S : Schema} [FindCol S "a" String] :
    Expr (Row S) (Row string_utf8_base64SelectSchema) :=
  Expr.consRow "string_utf8_base64" string_utf8_base64BuiltinOnCol Expr.nilRow

def string_utf8_base64UdfRow {S : Schema} [FindCol S "a" String] :
    Expr (Row S) (Row string_utf8_base64SelectSchema) :=
  Expr.consRow "string_utf8_base64" string_utf8_base64UdfOnCol Expr.nilRow

theorem string_utf8_base64_row_funcEq {S : Schema} [FindCol S "a" String]
    (row : Row S) :
    runExpr (string_utf8_base64BuiltinRow :
        Expr (Row S) (Row string_utf8_base64SelectSchema)) row =
      runExpr (string_utf8_base64UdfRow :
        Expr (Row S) (Row string_utf8_base64SelectSchema)) row := by
  simp [string_utf8_base64BuiltinRow, string_utf8_base64UdfRow, runExpr,
    string_utf8_base64_col_funcEq]

theorem string_utf8_base64_withColumnUpdate_pipeline {In Out : Type}
    {S : Schema} [FindCol S "a" String] (name : ColName)
    {Old : Type} [finder : FindCol S name Old]
    (pre : Pipeline In (Database S))
    (post : Pipeline (Database (Schema.replaceAt finder.proof String)) Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name string_utf8_base64BuiltinOnCol) post)
        input =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name string_utf8_base64UdfOnCol) post)
        input := by
  rw [runPipeline_append, runPipeline_append]
  change runPipeline post (runDFOp (DFOp.withColumnUpdate name
    string_utf8_base64BuiltinOnCol) (runPipeline pre input)) =
    runPipeline post (runDFOp (DFOp.withColumnUpdate name
    string_utf8_base64UdfOnCol) (runPipeline pre input))
  rw [DFOp_withColumnUpdate_equiv_of_funext name
    string_utf8_base64_col_funcEq]

theorem string_utf8_base64_withColumnAdd_pipeline {In Out : Type}
    {S : Schema} [FindCol S "a" String] (name : ColName)
    (pre : Pipeline In (Database S))
    (post : Pipeline (Database (S ⊕ [{ name := name, type := String }])) Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name string_utf8_base64BuiltinOnCol) post)
        input =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name string_utf8_base64UdfOnCol) post)
        input := by
  rw [runPipeline_append, runPipeline_append]
  change runPipeline post (runDFOp (DFOp.withColumnAdd name
    string_utf8_base64BuiltinOnCol) (runPipeline pre input)) =
    runPipeline post (runDFOp (DFOp.withColumnAdd name
    string_utf8_base64UdfOnCol) (runPipeline pre input))
  rw [DFOp_withColumnAdd_equiv_of_funext name
    string_utf8_base64_col_funcEq]

theorem string_utf8_base64_select_pipeline {In Out : Type}
    {S : Schema} [FindCol S "a" String]
    (pre : Pipeline In (Database S))
    (post : Pipeline (Database string_utf8_base64SelectSchema) Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.select string_utf8_base64BuiltinRow) post) input =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.select string_utf8_base64UdfRow) post) input := by
  exact @runPipeline_swap_op_context In Out (.flat S)
    (.flat string_utf8_base64SelectSchema) _ _ pre post
    (DFOp_select_equiv_of_funext string_utf8_base64_row_funcEq) input

theorem string_utf8_base64_orderBy_pipeline {In Out : Type}
    {S : Schema} [FindCol S "a" String]
    (ascending : Bool) (pre : Pipeline In (Database S))
    (post : Pipeline (Database S) Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr string_utf8_base64BuiltinOnCol ascending])
        post) input =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr string_utf8_base64UdfOnCol ascending])
        post) input := by
  exact @runPipeline_swap_op_context In Out (.flat S) (.flat S) _ _ pre post
    (by
      apply DFOp_orderBy_equiv_of_funext
      intro r1 r2
      unfold SortKey.lexCompare SortKey.byExpr
      simp [string_utf8_base64_col_funcEq]) input

theorem string_utf8_base64_groupBy_pipeline {In Out : Type}
    {S : Schema} [FindCol S "a" String]
    (pre : Pipeline In (Database S))
    (post : Pipeline (GroupedDatabase string_utf8_base64SelectSchema S) Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy string_utf8_base64BuiltinRow) post) input =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.groupBy string_utf8_base64UdfRow) post) input := by
  exact @runPipeline_swap_op_context In Out (.flat S)
    (.grouped string_utf8_base64SelectSchema S) _ _ pre post
    (DFOp_groupBy_equiv_of_funext string_utf8_base64_row_funcEq) input

theorem string_utf8_base64_dropDuplicates_pipeline {In Out : Type}
    {S : Schema} [FindCol S "a" String]
    (pre : Pipeline In (Database S))
    (post : Pipeline (Database S) Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates string_utf8_base64BuiltinRow) post) input =
      runPipeline (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates string_utf8_base64UdfRow) post) input := by
  exact @runPipeline_swap_op_context In Out (.flat S) (.flat S) _ _ pre post
    (DFOp_dropDuplicates_equiv_of_funext string_utf8_base64_row_funcEq) input

end LeanDBProof
