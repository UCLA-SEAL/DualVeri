import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_utf8_hex_upperBuiltin : Expr String String :=
  Expr.hex

def string_utf8_hex_upperUdf : Expr String String :=
  Expr.udf "string_utf8_hex_upper" (fun x => some (String.toHexUpper x))

theorem string_utf8_hex_upper_funcEq :
    ∀ x, runExpr string_utf8_hex_upperUdf x =
      runExpr string_utf8_hex_upperBuiltin x := by
  intro x
  simp [string_utf8_hex_upperUdf, string_utf8_hex_upperBuiltin, runExpr]

noncomputable def string_utf8_hex_upper : UdfPair String String where
  builtin := string_utf8_hex_upperBuiltin
  udf := string_utf8_hex_upperUdf
  funcEq := string_utf8_hex_upper_funcEq

theorem string_utf8_hex_upper_rewriteWithColumnUpdate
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
              string_utf8_hex_upperBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose string_utf8_hex_upperUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_hex_upper.rewriteWithColumnUpdate col_name pre post input

theorem string_utf8_hex_upper_rewriteWithColumnAdd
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
            ((Expr.byName in_name).compose string_utf8_hex_upperBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose string_utf8_hex_upperUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_hex_upper.rewriteWithColumnAdd in_name out_name pre post input

theorem string_utf8_hex_upper_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := String }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_utf8_hex_upperBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_utf8_hex_upperUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_hex_upper.rewriteSelect in_name out_name pre post input

theorem string_utf8_hex_upper_rewriteOrderBy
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
              ((Expr.byName in_name).compose string_utf8_hex_upperBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose string_utf8_hex_upperUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_hex_upper.rewriteOrderBy in_name ascending pre post input

theorem string_utf8_hex_upper_rewriteGroupBy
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
              ((Expr.byName in_name).compose string_utf8_hex_upperBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_utf8_hex_upperUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_hex_upper.rewriteGroupBy in_name out_name pre post input

theorem string_utf8_hex_upper_rewriteDropDuplicates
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
              ((Expr.byName in_name).compose string_utf8_hex_upperBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose string_utf8_hex_upperUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_hex_upper.rewriteDropDuplicates in_name key_name pre post input
