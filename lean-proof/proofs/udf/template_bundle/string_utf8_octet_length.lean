import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_utf8_octet_lengthBuiltin : Expr String Int :=
  Expr.octetLength

noncomputable def string_utf8_octet_lengthUdf : Expr String Int :=
  Expr.udf "string_utf8_octet_length" fun x =>
    some (Int.ofNat x.toUTF8.size)

theorem string_utf8_octet_length_funcEq : ∀ x,
    runExpr string_utf8_octet_lengthUdf x =
      runExpr string_utf8_octet_lengthBuiltin x := by
  intro x
  rfl

noncomputable def string_utf8_octet_length : UdfPair String Int where
  builtin := string_utf8_octet_lengthBuiltin
  udf := string_utf8_octet_lengthUdf
  funcEq := string_utf8_octet_length_funcEq

theorem string_utf8_octet_length_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                string_utf8_octet_lengthBuiltin))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose string_utf8_octet_lengthUdf))
            Pipeline.nil +++
          post)
        input :=
  string_utf8_octet_length.rewriteWithColumnUpdate col_name pre post input

theorem string_utf8_octet_length_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose string_utf8_octet_lengthBuiltin))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose string_utf8_octet_lengthUdf))
            Pipeline.nil +++
          post)
        input :=
  string_utf8_octet_length.rewriteWithColumnAdd in_name out_name pre post input

theorem string_utf8_octet_length_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose string_utf8_octet_lengthBuiltin)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose string_utf8_octet_lengthUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input :=
  string_utf8_octet_length.rewriteSelect in_name out_name pre post input

theorem string_utf8_octet_length_rewriteOrderBy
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
                ((Expr.byName in_name).compose string_utf8_octet_lengthBuiltin)
                ascending])
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose string_utf8_octet_lengthUdf)
                ascending])
            Pipeline.nil +++
          post)
        input :=
  string_utf8_octet_length.rewriteOrderBy in_name ascending pre post input

theorem string_utf8_octet_length_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose string_utf8_octet_lengthBuiltin)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose string_utf8_octet_lengthUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input :=
  string_utf8_octet_length.rewriteGroupBy in_name out_name pre post input

theorem string_utf8_octet_length_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose string_utf8_octet_lengthBuiltin)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose string_utf8_octet_lengthUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input :=
  string_utf8_octet_length.rewriteDropDuplicates in_name key_name pre post input
