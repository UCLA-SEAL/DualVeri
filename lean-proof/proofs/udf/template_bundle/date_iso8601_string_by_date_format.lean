import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof
open PropertySkeleton.Bundle

noncomputable def date_iso8601_string_by_date_formatBuiltin :
    Expr Std.Time.PlainDate String :=
  Expr.dateFormat "yyyy-MM-dd"

noncomputable def date_iso8601_string_by_date_formatUdf :
    Expr Std.Time.PlainDate String :=
  Expr.udf "date_iso8601_string_by_date_format"
    (fun x => some (Std.Time.PlainDate.formatPattern x "yyyy-MM-dd"))

theorem date_iso8601_string_by_date_format_funcEq :
    ∀ x, runExpr date_iso8601_string_by_date_formatUdf x =
      runExpr date_iso8601_string_by_date_formatBuiltin x := by
  intro x
  simp [date_iso8601_string_by_date_formatUdf,
    date_iso8601_string_by_date_formatBuiltin, runExpr]

noncomputable def date_iso8601_string_by_date_format :
    UdfPair Std.Time.PlainDate String where
  builtin := date_iso8601_string_by_date_formatBuiltin
  udf := date_iso8601_string_by_date_formatUdf
  funcEq := date_iso8601_string_by_date_format_funcEq

theorem date_iso8601_string_by_date_format_withColumnUpdate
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
              date_iso8601_string_by_date_formatBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_iso8601_string_by_date_formatUdf))
          Pipeline.nil +++ post)
      input :=
  date_iso8601_string_by_date_format.rewriteWithColumnUpdate
    col_name pre post input

theorem date_iso8601_string_by_date_format_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
              date_iso8601_string_by_date_formatBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_iso8601_string_by_date_formatUdf))
          Pipeline.nil +++ post)
      input :=
  date_iso8601_string_by_date_format.rewriteWithColumnAdd
    in_name out_name pre post input

theorem date_iso8601_string_by_date_format_select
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
                date_iso8601_string_by_date_formatBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                date_iso8601_string_by_date_formatUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  date_iso8601_string_by_date_format.rewriteSelect
    in_name out_name pre post input

theorem date_iso8601_string_by_date_format_orderBy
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
                date_iso8601_string_by_date_formatBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                date_iso8601_string_by_date_formatUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  date_iso8601_string_by_date_format.rewriteOrderBy
    in_name ascending pre post input

theorem date_iso8601_string_by_date_format_groupBy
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
                date_iso8601_string_by_date_formatBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                date_iso8601_string_by_date_formatUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  date_iso8601_string_by_date_format.rewriteGroupBy
    in_name out_name pre post input

theorem date_iso8601_string_by_date_format_dropDuplicates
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
                date_iso8601_string_by_date_formatBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                date_iso8601_string_by_date_formatUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  date_iso8601_string_by_date_format.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
