import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable section

noncomputable def string_concat_ws_dash_null_skippingBuiltin :
    Expr (String × String × String) String :=
  let x : Expr (String × String × String) String := Expr.fst
  let y : Expr (String × String × String) String :=
    (Expr.snd : Expr (String × String × String) (String × String)).compose
      (Expr.fst : Expr (String × String) String)
  let z : Expr (String × String × String) String :=
    (Expr.snd : Expr (String × String × String) (String × String)).compose
      (Expr.snd : Expr (String × String) String)
  Expr.concatWs "-" (Expr.concatWs "-" x y) z

noncomputable def string_concat_ws_dash_null_skippingUdf :
    Expr (String × String × String) String :=
  Expr.udf "string_concat_ws_dash_null_skipping" fun p =>
    some (p.1 ++ "-" ++ p.2.1 ++ "-" ++ p.2.2)

theorem string_concat_ws_dash_null_skipping_funcEq :
    ∀ x, runExpr string_concat_ws_dash_null_skippingUdf x =
      runExpr string_concat_ws_dash_null_skippingBuiltin x := by
  rintro ⟨x, y, z⟩
  rfl

noncomputable def string_concat_ws_dash_null_skipping :
    UdfPair3 String String String String := {
  builtin := string_concat_ws_dash_null_skippingBuiltin
  udf := string_concat_ws_dash_null_skippingUdf
  funcEq := string_concat_ws_dash_null_skipping_funcEq
}

noncomputable abbrev string_concat_ws_dash_null_skippingCols
    {RowSchema : Schema} (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String] :
    Expr (Row RowSchema) (String × String × String) :=
  (Expr.byName in_name1).pair
    ((Expr.byName in_name2).pair (Expr.byName in_name3))

theorem string_concat_ws_dash_null_skipping_withColumnUpdate
    {τ : Type} {RowSchema : Schema} {PreInput PostOutput : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [target : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt (FindCol.proof (self := target)) String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            ((string_concat_ws_dash_null_skippingCols
              in_name1 in_name2 in_name3).compose
              string_concat_ws_dash_null_skippingBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            ((string_concat_ws_dash_null_skippingCols
              in_name1 in_name2 in_name3).compose
              string_concat_ws_dash_null_skippingUdf))
          Pipeline.nil +++ post)
      input := by
  exact string_concat_ws_dash_null_skipping.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem string_concat_ws_dash_null_skipping_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((string_concat_ws_dash_null_skippingCols
              in_name1 in_name2 in_name3).compose
              string_concat_ws_dash_null_skippingBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((string_concat_ws_dash_null_skippingCols
              in_name1 in_name2 in_name3).compose
              string_concat_ws_dash_null_skippingUdf))
          Pipeline.nil +++ post)
      input := by
  exact string_concat_ws_dash_null_skipping.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem string_concat_ws_dash_null_skipping_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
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
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact string_concat_ws_dash_null_skipping.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem string_concat_ws_dash_null_skipping_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingUdf)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact string_concat_ws_dash_null_skipping.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem string_concat_ws_dash_null_skipping_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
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
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact string_concat_ws_dash_null_skipping.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem string_concat_ws_dash_null_skipping_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((string_concat_ws_dash_null_skippingCols
                in_name1 in_name2 in_name3).compose
                string_concat_ws_dash_null_skippingUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact string_concat_ws_dash_null_skipping.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input

end
