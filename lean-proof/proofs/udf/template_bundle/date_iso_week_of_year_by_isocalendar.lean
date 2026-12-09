import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof
open PropertySkeleton.Bundle

noncomputable def date_iso_week_of_year_by_isocalendarBuiltin :
    Expr Std.Time.PlainDate Int :=
  Expr.weekOfYear

noncomputable def date_iso_week_of_year_by_isocalendarUdf :
    Expr Std.Time.PlainDate Int :=
  Expr.udf "date_iso_week_of_year_by_isocalendar" (fun x =>
    some x.weekOfYear.val)

theorem date_iso_week_of_year_by_isocalendar_funcEq :
    ∀ x, runExpr date_iso_week_of_year_by_isocalendarUdf x =
      runExpr date_iso_week_of_year_by_isocalendarBuiltin x := by
  intro x
  simp [date_iso_week_of_year_by_isocalendarUdf,
    date_iso_week_of_year_by_isocalendarBuiltin, runExpr]

noncomputable def date_iso_week_of_year_by_isocalendar :
    UdfPair Std.Time.PlainDate Int where
  builtin := date_iso_week_of_year_by_isocalendarBuiltin
  udf := date_iso_week_of_year_by_isocalendarUdf
  funcEq := date_iso_week_of_year_by_isocalendar_funcEq

theorem date_iso_week_of_year_by_isocalendar_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (Schema.replaceAt FindCol.proof Int)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_iso_week_of_year_by_isocalendarBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_iso_week_of_year_by_isocalendarUdf))
          Pipeline.nil +++
        post)
      input :=
  date_iso_week_of_year_by_isocalendar.rewriteWithColumnUpdate
    col_name pre post input

theorem date_iso_week_of_year_by_isocalendar_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat
          (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_iso_week_of_year_by_isocalendarBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_iso_week_of_year_by_isocalendarUdf))
          Pipeline.nil +++
        post)
      input :=
  date_iso_week_of_year_by_isocalendar.rewriteWithColumnAdd
    in_name out_name pre post input

theorem date_iso_week_of_year_by_isocalendar_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat [{ name := out_name, type := Int }]).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                date_iso_week_of_year_by_isocalendarBuiltin)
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
                date_iso_week_of_year_by_isocalendarUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  date_iso_week_of_year_by_isocalendar.rewriteSelect
    in_name out_name pre post input

theorem date_iso_week_of_year_by_isocalendar_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
                date_iso_week_of_year_by_isocalendarBuiltin)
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
                date_iso_week_of_year_by_isocalendarUdf)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  date_iso_week_of_year_by_isocalendar.rewriteOrderBy
    in_name ascending pre post input

theorem date_iso_week_of_year_by_isocalendar_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
              ((Expr.byName in_name).compose
                date_iso_week_of_year_by_isocalendarBuiltin)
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
                date_iso_week_of_year_by_isocalendarUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  date_iso_week_of_year_by_isocalendar.rewriteGroupBy
    in_name out_name pre post input

theorem date_iso_week_of_year_by_isocalendar_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                date_iso_week_of_year_by_isocalendarBuiltin)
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
                date_iso_week_of_year_by_isocalendarUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  date_iso_week_of_year_by_isocalendar.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
