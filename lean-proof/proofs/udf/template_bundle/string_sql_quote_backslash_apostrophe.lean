import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof

open PropertySkeleton.Bundle

def string_sql_quote_backslash_apostropheBuiltin : Expr String String :=
  Expr.concatWs ""
    (Expr.concatWs "" (Expr.lit "'")
      (Expr.replace
        (Expr.replace (Expr.id : Expr String String)
          (Expr.lit "\\") (Expr.lit "\\\\"))
        (Expr.lit "'") (Expr.lit "\\'")))
    (Expr.lit "'")

def string_sql_quote_backslash_apostropheUdf : Expr String String :=
  Expr.udf "string_sql_quote_backslash_apostrophe"
    (fun x : String =>
      "'" ++ (x.replace "\\" "\\\\").replace "'" "\\'" ++ "'")

theorem string_sql_quote_backslash_apostrophe_funcEq :
    ∀ x, runExpr string_sql_quote_backslash_apostropheUdf x =
      runExpr string_sql_quote_backslash_apostropheBuiltin x := by
  intro x
  simp [string_sql_quote_backslash_apostropheUdf,
    string_sql_quote_backslash_apostropheBuiltin, runExpr]

def string_sql_quote_backslash_apostrophe : UdfPair String String where
  builtin := string_sql_quote_backslash_apostropheBuiltin
  udf := string_sql_quote_backslash_apostropheUdf
  funcEq := string_sql_quote_backslash_apostrophe_funcEq

theorem string_sql_quote_backslash_apostrophe_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_sql_quote_backslash_apostropheBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_sql_quote_backslash_apostropheUdf))
          Pipeline.nil +++
        post)
      input :=
  UdfPair.rewriteWithColumnUpdate
    string_sql_quote_backslash_apostrophe col_name pre post input

theorem string_sql_quote_backslash_apostrophe_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_sql_quote_backslash_apostropheBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_sql_quote_backslash_apostropheUdf))
          Pipeline.nil +++
        post)
      input :=
  UdfPair.rewriteWithColumnAdd
    string_sql_quote_backslash_apostrophe in_name out_name pre post input

theorem string_sql_quote_backslash_apostrophe_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := String }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  UdfPair.rewriteSelect
    string_sql_quote_backslash_apostrophe in_name out_name pre post input

theorem string_sql_quote_backslash_apostrophe_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name String]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheUdf)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  UdfPair.rewriteOrderBy
    string_sql_quote_backslash_apostrophe in_name ascending pre post input

theorem string_sql_quote_backslash_apostrophe_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := out_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := String }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  UdfPair.rewriteGroupBy
    string_sql_quote_backslash_apostrophe in_name out_name pre post input

theorem string_sql_quote_backslash_apostrophe_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := key_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                string_sql_quote_backslash_apostropheUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  UdfPair.rewriteDropDuplicates
    string_sql_quote_backslash_apostrophe in_name key_name pre post input

end LeanDBProof
