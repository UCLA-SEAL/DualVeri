import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof

open PropertySkeleton.Bundle

noncomputable def string_replace_overlapping_a_a_by_bBuiltin : Expr String String :=
  Expr.replace Expr.id (Expr.lit "aa") (Expr.lit "b")

noncomputable def string_replace_overlapping_a_a_by_bUdf : Expr String String :=
  Expr.udf "string_replace_overlapping_a_a_by_b"
    (fun x => some (x.replace "aa" "b"))

theorem string_replace_overlapping_a_a_by_b_funcEq :
    ∀ x, runExpr string_replace_overlapping_a_a_by_bUdf x =
      runExpr string_replace_overlapping_a_a_by_bBuiltin x := by
  intro x
  simp [string_replace_overlapping_a_a_by_bUdf,
    string_replace_overlapping_a_a_by_bBuiltin, runExpr]

noncomputable def string_replace_overlapping_a_a_by_b : UdfPair String String where
  builtin := string_replace_overlapping_a_a_by_bBuiltin
  udf := string_replace_overlapping_a_a_by_bUdf
  funcEq := string_replace_overlapping_a_a_by_b_funcEq

theorem string_replace_overlapping_a_a_by_b_rewriteWithColumnUpdate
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
                string_replace_overlapping_a_a_by_bBuiltin))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                string_replace_overlapping_a_a_by_bUdf))
            Pipeline.nil +++ post)
        input :=
  string_replace_overlapping_a_a_by_b.rewriteWithColumnUpdate
    col_name pre post input

theorem string_replace_overlapping_a_a_by_b_rewriteWithColumnAdd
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
              ((Expr.byName in_name).compose
                string_replace_overlapping_a_a_by_bBuiltin))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                string_replace_overlapping_a_a_by_bUdf))
            Pipeline.nil +++ post)
        input :=
  string_replace_overlapping_a_a_by_b.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_replace_overlapping_a_a_by_b_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline (DataKind.flat [{ name := out_name, type := String }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  string_replace_overlapping_a_a_by_bBuiltin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  string_replace_overlapping_a_a_by_bUdf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input :=
  string_replace_overlapping_a_a_by_b.rewriteSelect
    in_name out_name pre post input

theorem string_replace_overlapping_a_a_by_b_rewriteOrderBy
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
                  string_replace_overlapping_a_a_by_bBuiltin)
                ascending])
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose
                  string_replace_overlapping_a_a_by_bUdf)
                ascending])
            Pipeline.nil +++ post)
        input :=
  string_replace_overlapping_a_a_by_b.rewriteOrderBy
    in_name ascending pre post input

theorem string_replace_overlapping_a_a_by_b_rewriteGroupBy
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
                ((Expr.byName in_name).compose
                  string_replace_overlapping_a_a_by_bBuiltin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  string_replace_overlapping_a_a_by_bUdf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input :=
  string_replace_overlapping_a_a_by_b.rewriteGroupBy
    in_name out_name pre post input

theorem string_replace_overlapping_a_a_by_b_rewriteDropDuplicates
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
                  string_replace_overlapping_a_a_by_bBuiltin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose
                  string_replace_overlapping_a_a_by_bUdf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input :=
  string_replace_overlapping_a_a_by_b.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
