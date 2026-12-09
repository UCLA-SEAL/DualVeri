import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

noncomputable def string_sql_quote_backslash_apostropheBuiltin :
    Expr String String :=
  let escapedBackslash : Expr String String :=
    Expr.replace Expr.id (Expr.lit "\\") (Expr.lit "\\\\")
  let escapedApostrophe : Expr String String :=
    Expr.replace escapedBackslash (Expr.lit "'") (Expr.lit "\\'")
  Expr.concatString (Expr.concatString (Expr.lit "'") escapedApostrophe)
    (Expr.lit "'")

noncomputable def string_sql_quote_backslash_apostropheUdf :
    Expr String String :=
  Expr.udf "string_sql_quote_backslash_apostrophe" fun x : String =>
    some ("'" ++ (x.replace "\\" "\\\\").replace "'" "\\'" ++ "'")

private theorem string_sql_quote_backslash_apostropheFuncEq (x : String) :
    runExpr string_sql_quote_backslash_apostropheBuiltin x =
      runExpr string_sql_quote_backslash_apostropheUdf x := by
  simp [string_sql_quote_backslash_apostropheBuiltin,
    string_sql_quote_backslash_apostropheUdf, runExpr]

noncomputable def string_sql_quote_backslash_apostropheOnColumn
    {RowSchema : Schema} (name : ColName) [FindCol RowSchema name String]
    (e : Expr String String) : Expr (Row RowSchema) String :=
  (Expr.col (FindCol.proof : ColumnRef RowSchema name String)).compose e

private theorem string_sql_quote_backslash_apostropheOnColumnEq
    {RowSchema : Schema} (name : ColName) [FindCol RowSchema name String]
    (row : Row RowSchema) :
    runExpr
        (string_sql_quote_backslash_apostropheOnColumn name
          string_sql_quote_backslash_apostropheBuiltin) row =
      runExpr
        (string_sql_quote_backslash_apostropheOnColumn name
          string_sql_quote_backslash_apostropheUdf) row := by
  simp [string_sql_quote_backslash_apostropheOnColumn, runExpr,
    string_sql_quote_backslash_apostropheFuncEq]

abbrev StringSingletonSchema (name : ColName) : Schema :=
  [{ name := name, type := String }]

noncomputable def string_sql_quote_backslash_apostropheSingletonRow
    {RowSchema : Schema} (argName outName : ColName)
    [FindCol RowSchema argName String] (e : Expr String String) :
    Expr (Row RowSchema) (Row (StringSingletonSchema outName)) :=
  Expr.consRow outName
    (string_sql_quote_backslash_apostropheOnColumn argName e)
    Expr.nilRow

private theorem string_sql_quote_backslash_apostropheSingletonRowEq
    {RowSchema : Schema} (argName outName : ColName)
    [FindCol RowSchema argName String] (row : Row RowSchema) :
    runExpr
        (string_sql_quote_backslash_apostropheSingletonRow argName outName
          string_sql_quote_backslash_apostropheBuiltin) row =
      runExpr
        (string_sql_quote_backslash_apostropheSingletonRow argName outName
          string_sql_quote_backslash_apostropheUdf) row := by
  simp [string_sql_quote_backslash_apostropheSingletonRow, runExpr,
    string_sql_quote_backslash_apostropheOnColumnEq]

theorem runPipeline_context_eq_of_DFOp_equiv
    {In Out : Type} {InputKind OutputKind : DataKind}
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    {op opAlt : DFOp InputKind OutputKind} (h : op ≈ opAlt)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  simp [runPipeline_append, runPipeline, h (runPipeline pre input)]

theorem string_sql_quote_backslash_apostrophe_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} (name : ColName)
    [FindCol RowSchema name String]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt
        (FindCol.proof : ColumnRef RowSchema name String) String)) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (string_sql_quote_backslash_apostropheOnColumn name
              string_sql_quote_backslash_apostropheBuiltin)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate name
            (string_sql_quote_backslash_apostropheOnColumn name
              string_sql_quote_backslash_apostropheUdf)) post) input := by
  exact runPipeline_context_eq_of_DFOp_equiv
    (InputKind := DataKind.flat RowSchema)
    (OutputKind := DataKind.flat (Schema.replaceAt
      (FindCol.proof : ColumnRef RowSchema name String) String)) pre post
    (DFOp_withColumnUpdate_equiv_of_funext name
      (string_sql_quote_backslash_apostropheOnColumnEq name)) input

theorem string_sql_quote_backslash_apostrophe_withColumnAdd
    {In Out : Type} {RowSchema : Schema} (argName newName : ColName)
    [FindCol RowSchema argName String]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := newName, type := String }])) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd newName
            (string_sql_quote_backslash_apostropheOnColumn argName
              string_sql_quote_backslash_apostropheBuiltin)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd newName
            (string_sql_quote_backslash_apostropheOnColumn argName
              string_sql_quote_backslash_apostropheUdf)) post) input := by
  exact runPipeline_context_eq_of_DFOp_equiv
    (InputKind := DataKind.flat RowSchema)
    (OutputKind := DataKind.flat
      (RowSchema ⊕ [{ name := newName, type := String }])) pre post
    (DFOp_withColumnAdd_equiv_of_funext newName
      (string_sql_quote_backslash_apostropheOnColumnEq argName)) input

theorem string_sql_quote_backslash_apostrophe_select
    {In Out : Type} {RowSchema : Schema} (argName outName : ColName)
    [FindCol RowSchema argName String]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (StringSingletonSchema outName)) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (string_sql_quote_backslash_apostropheSingletonRow argName outName
              string_sql_quote_backslash_apostropheBuiltin)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select
            (string_sql_quote_backslash_apostropheSingletonRow argName outName
              string_sql_quote_backslash_apostropheUdf)) post) input := by
  exact runPipeline_context_eq_of_DFOp_equiv
    (InputKind := DataKind.flat RowSchema)
    (OutputKind := DataKind.flat (StringSingletonSchema outName)) pre post
    (DFOp_select_equiv_of_funext
      (string_sql_quote_backslash_apostropheSingletonRowEq argName outName))
    input

theorem string_sql_quote_backslash_apostrophe_orderBy
    {In Out : Type} {RowSchema : Schema} (argName : ColName)
    [FindCol RowSchema argName String] (ascending : Bool)
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (string_sql_quote_backslash_apostropheOnColumn argName
                string_sql_quote_backslash_apostropheBuiltin) ascending]) post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (string_sql_quote_backslash_apostropheOnColumn argName
                string_sql_quote_backslash_apostropheUdf) ascending]) post)
        input := by
  exact runPipeline_context_eq_of_DFOp_equiv
    (InputKind := DataKind.flat RowSchema)
    (OutputKind := DataKind.flat RowSchema) pre post
    (DFOp_orderBy_equiv_of_funext (by
      intro r1 r2
      simp [SortKey.lexCompare, SortKey.byExpr,
        string_sql_quote_backslash_apostropheOnColumnEq])) input

theorem string_sql_quote_backslash_apostrophe_groupBy
    {In Out : Type} {RowSchema : Schema} (argName outName : ColName)
    [FindCol RowSchema argName String]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase (StringSingletonSchema outName) RowSchema) Out)
    (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (string_sql_quote_backslash_apostropheSingletonRow argName outName
              string_sql_quote_backslash_apostropheBuiltin)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy
            (string_sql_quote_backslash_apostropheSingletonRow argName outName
              string_sql_quote_backslash_apostropheUdf)) post) input := by
  exact runPipeline_context_eq_of_DFOp_equiv
    (InputKind := DataKind.flat RowSchema)
    (OutputKind := DataKind.grouped (StringSingletonSchema outName) RowSchema)
    pre post
    (DFOp_groupBy_equiv_of_funext
      (string_sql_quote_backslash_apostropheSingletonRowEq argName outName))
    input

theorem string_sql_quote_backslash_apostrophe_dropDuplicates
    {In Out : Type} {RowSchema : Schema} (argName outName : ColName)
    [FindCol RowSchema argName String]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (input : In) :
    runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (string_sql_quote_backslash_apostropheSingletonRow argName outName
              string_sql_quote_backslash_apostropheBuiltin)) post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates
            (string_sql_quote_backslash_apostropheSingletonRow argName outName
              string_sql_quote_backslash_apostropheUdf)) post) input := by
  exact runPipeline_context_eq_of_DFOp_equiv
    (InputKind := DataKind.flat RowSchema)
    (OutputKind := DataKind.flat RowSchema) pre post
    (DFOp_dropDuplicates_equiv_of_funext
      (string_sql_quote_backslash_apostropheSingletonRowEq argName outName))
    input

end LeanDBProof
