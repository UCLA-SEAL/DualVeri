import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def date_month_name_english_by_month_tableBuiltin :
    Expr Std.Time.PlainDate String :=
  Expr.monthName

noncomputable def date_month_name_english_by_month_tableUdfFn
    (x : Std.Time.PlainDate) : Option String :=
  some <|
    (["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep",
      "Oct", "Nov", "Dec"][x.month.toNat - 1]?.getD "")

noncomputable def date_month_name_english_by_month_tableUdf :
    Expr Std.Time.PlainDate String :=
  Expr.udf "date_month_name_english_by_month_table"
    date_month_name_english_by_month_tableUdfFn

theorem date_month_name_english_by_month_table_funcEq :
    ∀ x,
      runExpr date_month_name_english_by_month_tableUdf x =
        runExpr date_month_name_english_by_month_tableBuiltin x := by
  intro x
  unfold date_month_name_english_by_month_tableUdf
  unfold date_month_name_english_by_month_tableBuiltin
  unfold date_month_name_english_by_month_tableUdfFn
  unfold runExpr
  simp [Std.Time.PlainDate.monthName]

noncomputable def date_month_name_english_by_month_table :
    UdfPair Std.Time.PlainDate String where
  builtin := date_month_name_english_by_month_tableBuiltin
  udf := date_month_name_english_by_month_tableUdf
  funcEq := date_month_name_english_by_month_table_funcEq

theorem date_month_name_english_by_month_table_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name Std.Time.PlainDate]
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
              date_month_name_english_by_month_tableBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_month_name_english_by_month_tableUdf))
          Pipeline.nil +++
        post)
      input :=
  date_month_name_english_by_month_table.rewriteWithColumnUpdate
    col_name pre post input

theorem date_month_name_english_by_month_table_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
            ((Expr.byName in_name).compose
              date_month_name_english_by_month_tableBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_month_name_english_by_month_tableUdf))
          Pipeline.nil +++
        post)
      input :=
  date_month_name_english_by_month_table.rewriteWithColumnAdd
    in_name out_name pre post input

theorem date_month_name_english_by_month_table_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
                date_month_name_english_by_month_tableBuiltin)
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
                date_month_name_english_by_month_tableUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  date_month_name_english_by_month_table.rewriteSelect
    in_name out_name pre post input

theorem date_month_name_english_by_month_table_rewriteOrderBy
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
                date_month_name_english_by_month_tableBuiltin)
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
                date_month_name_english_by_month_tableUdf)
              ascending])
          Pipeline.nil +++
        post)
      input :=
  date_month_name_english_by_month_table.rewriteOrderBy
    in_name ascending pre post input

theorem date_month_name_english_by_month_table_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
                date_month_name_english_by_month_tableBuiltin)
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
                date_month_name_english_by_month_tableUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  date_month_name_english_by_month_table.rewriteGroupBy
    in_name out_name pre post input

theorem date_month_name_english_by_month_table_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
                date_month_name_english_by_month_tableBuiltin)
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
                date_month_name_english_by_month_tableUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input :=
  date_month_name_english_by_month_table.rewriteDropDuplicates
    in_name key_name pre post input
