import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_overlay_fixed_sliceBuiltin : Expr String String :=
  Expr.overlay Expr.id (Expr.lit "XY") (Expr.lit 2) (Expr.lit 3)

def string_overlay_fixed_sliceUdfFun (x : String) : Option String :=
  some <|
    String.ofList (List.take 1 x.toList) ++
      "XY" ++
        String.ofList (List.drop 4 x.toList)

noncomputable def string_overlay_fixed_sliceUdf : Expr String String :=
  Expr.udf "string_overlay_fixed_slice" string_overlay_fixed_sliceUdfFun

theorem string_overlay_fixed_slice_funcEq :
    ∀ x, runExpr string_overlay_fixed_sliceUdf x =
      runExpr string_overlay_fixed_sliceBuiltin x := by
  intro x
  simp [string_overlay_fixed_sliceUdf, string_overlay_fixed_sliceBuiltin,
    string_overlay_fixed_sliceUdfFun, runExpr]

noncomputable def string_overlay_fixed_slice : UdfPair String String where
  builtin := string_overlay_fixed_sliceBuiltin
  udf := string_overlay_fixed_sliceUdf
  funcEq := string_overlay_fixed_slice_funcEq

theorem string_overlay_fixed_slice_rewriteWithColumnUpdate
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
                string_overlay_fixed_sliceBuiltin))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                string_overlay_fixed_sliceUdf))
            Pipeline.nil +++
          post)
        input := by
  exact string_overlay_fixed_slice.rewriteWithColumnUpdate col_name pre post input

theorem string_overlay_fixed_slice_rewriteWithColumnAdd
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
                string_overlay_fixed_sliceBuiltin))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                string_overlay_fixed_sliceUdf))
            Pipeline.nil +++
          post)
        input := by
  exact string_overlay_fixed_slice.rewriteWithColumnAdd in_name out_name pre post input

theorem string_overlay_fixed_slice_rewriteSelect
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
                ((Expr.byName in_name).compose string_overlay_fixed_sliceBuiltin)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose string_overlay_fixed_sliceUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact string_overlay_fixed_slice.rewriteSelect in_name out_name pre post input

theorem string_overlay_fixed_slice_rewriteOrderBy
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
                ((Expr.byName in_name).compose string_overlay_fixed_sliceBuiltin)
                ascending])
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose string_overlay_fixed_sliceUdf)
                ascending])
            Pipeline.nil +++
          post)
        input := by
  exact string_overlay_fixed_slice.rewriteOrderBy in_name ascending pre post input

theorem string_overlay_fixed_slice_rewriteGroupBy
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
                ((Expr.byName in_name).compose string_overlay_fixed_sliceBuiltin)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose string_overlay_fixed_sliceUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact string_overlay_fixed_slice.rewriteGroupBy in_name out_name pre post input

theorem string_overlay_fixed_slice_rewriteDropDuplicates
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
                ((Expr.byName in_name).compose string_overlay_fixed_sliceBuiltin)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose string_overlay_fixed_sliceUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact string_overlay_fixed_slice.rewriteDropDuplicates
    in_name key_name pre post input
