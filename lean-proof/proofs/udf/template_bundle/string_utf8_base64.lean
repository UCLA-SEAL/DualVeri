import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_utf8_base64Builtin : Expr String String :=
  (Expr.cast : Expr String ByteArray).compose Expr.base64

def string_utf8_base64Udf : Expr String String :=
  Expr.udf "string_utf8_base64" (fun x =>
    some (base64EncodeBytes x.toUTF8.toList))

theorem string_utf8_base64_funcEq :
    ∀ x, runExpr string_utf8_base64Udf x =
      runExpr string_utf8_base64Builtin x := by
  intro x
  simp [string_utf8_base64Udf, string_utf8_base64Builtin, runExpr,
    Castable.cast]

noncomputable def string_utf8_base64 : UdfPair String String where
  builtin := string_utf8_base64Builtin
  udf := string_utf8_base64Udf
  funcEq := string_utf8_base64_funcEq

theorem string_utf8_base64_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose string_utf8_base64Builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose string_utf8_base64Udf))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_base64.rewriteWithColumnUpdate col_name pre post input

theorem string_utf8_base64_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose string_utf8_base64Builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose string_utf8_base64Udf))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_base64.rewriteWithColumnAdd in_name out_name pre post input

theorem string_utf8_base64_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat [{ name := out_name, type := String }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_utf8_base64Builtin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_utf8_base64Udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_base64.rewriteSelect in_name out_name pre post input

theorem string_utf8_base64_rewriteOrderBy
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
              ((Expr.byName in_name).compose string_utf8_base64Builtin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose string_utf8_base64Udf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_base64.rewriteOrderBy in_name ascending pre post input

theorem string_utf8_base64_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := out_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := String }] RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_utf8_base64Builtin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_utf8_base64Udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_base64.rewriteGroupBy in_name out_name pre post input

theorem string_utf8_base64_rewriteDropDuplicates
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
              ((Expr.byName in_name).compose string_utf8_base64Builtin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose string_utf8_base64Udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_utf8_base64.rewriteDropDuplicates in_name key_name pre post input
