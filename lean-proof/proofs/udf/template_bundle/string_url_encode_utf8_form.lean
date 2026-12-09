import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_url_encode_utf8_formBuiltin : Expr String String :=
  Expr.urlEncode

noncomputable def string_url_encode_utf8_formUdf : Expr String String :=
  Expr.udf "string_url_encode_utf8_form" (fun x => some (String.urlEncode x))

theorem string_url_encode_utf8_form_funcEq :
    ∀ x, runExpr string_url_encode_utf8_formUdf x =
      runExpr string_url_encode_utf8_formBuiltin x := by
  intro x
  rw [string_url_encode_utf8_formUdf, string_url_encode_utf8_formBuiltin]
  repeat rw [runExpr.eq_def]

noncomputable def string_url_encode_utf8_form : UdfPair String String where
  builtin := string_url_encode_utf8_formBuiltin
  udf := string_url_encode_utf8_formUdf
  funcEq := string_url_encode_utf8_form_funcEq

theorem string_url_encode_utf8_form_rewriteWithColumnUpdate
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
            ((Expr.byName col_name).compose
              string_url_encode_utf8_formBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose string_url_encode_utf8_formUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_url_encode_utf8_form.rewriteWithColumnUpdate
    col_name pre post input

theorem string_url_encode_utf8_form_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (RowSchema ⊕ [{ name := out_name, type := String }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose string_url_encode_utf8_formBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose string_url_encode_utf8_formUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_url_encode_utf8_form.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_url_encode_utf8_form_rewriteSelect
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
              ((Expr.byName in_name).compose string_url_encode_utf8_formBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_url_encode_utf8_formUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_url_encode_utf8_form.rewriteSelect
    in_name out_name pre post input

theorem string_url_encode_utf8_form_rewriteOrderBy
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
              ((Expr.byName in_name).compose string_url_encode_utf8_formBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose string_url_encode_utf8_formUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_url_encode_utf8_form.rewriteOrderBy
    in_name ascending pre post input

theorem string_url_encode_utf8_form_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := out_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped
          [{ name := out_name, type := String }]
          RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_url_encode_utf8_formBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose string_url_encode_utf8_formUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_url_encode_utf8_form.rewriteGroupBy
    in_name out_name pre post input

theorem string_url_encode_utf8_form_rewriteDropDuplicates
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
              ((Expr.byName in_name).compose string_url_encode_utf8_formBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose string_url_encode_utf8_formUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_url_encode_utf8_form.rewriteDropDuplicates
    in_name key_name pre post input
