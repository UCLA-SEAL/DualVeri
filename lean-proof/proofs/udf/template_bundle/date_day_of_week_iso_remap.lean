import LeanDBProof.PropertySkeleton.Bundle.UDF
import LeanDBProof.Basic

open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

abbrev DateDayInput := Std.Time.PlainDate

noncomputable def date_day_of_week_iso_remapBuiltin :
    Expr DateDayInput Int :=
  Expr.dayOfWeek

noncomputable def date_day_of_week_iso_remapUdf :
    Expr DateDayInput Int :=
  Expr.udf "date_day_of_week_iso_remap" fun x =>
    some ((x.weekday.toOrdinal.val % 7) + 1)

theorem date_day_of_week_iso_remap_funcEq :
    ∀ x, runExpr date_day_of_week_iso_remapUdf x =
      runExpr date_day_of_week_iso_remapBuiltin x := by
  intro x
  simp [date_day_of_week_iso_remapUdf, date_day_of_week_iso_remapBuiltin,
    runExpr, Std.Time.PlainDate.sparkDayOfWeek]

noncomputable def date_day_of_week_iso_remap :
    UdfPair DateDayInput Int where
  builtin := date_day_of_week_iso_remapBuiltin
  udf := date_day_of_week_iso_remapUdf
  funcEq := date_day_of_week_iso_remap_funcEq

theorem date_day_of_week_iso_remap_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name DateDayInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_day_of_week_iso_remapBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_day_of_week_iso_remapUdf))
          Pipeline.nil +++ post)
      input := by
  exact date_day_of_week_iso_remap.rewriteWithColumnUpdate
    col_name pre post input

theorem date_day_of_week_iso_remap_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name DateDayInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_day_of_week_iso_remapBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose date_day_of_week_iso_remapUdf))
          Pipeline.nil +++ post)
      input := by
  exact date_day_of_week_iso_remap.rewriteWithColumnAdd
    in_name out_name pre post input

theorem date_day_of_week_iso_remap_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name DateDayInput]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                date_day_of_week_iso_remapBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose date_day_of_week_iso_remapUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact date_day_of_week_iso_remap.rewriteSelect
    in_name out_name pre post input

theorem date_day_of_week_iso_remap_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name DateDayInput]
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
                date_day_of_week_iso_remapBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose date_day_of_week_iso_remapUdf)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact date_day_of_week_iso_remap.rewriteOrderBy
    in_name ascending pre post input

theorem date_day_of_week_iso_remap_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name DateDayInput]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                date_day_of_week_iso_remapBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose date_day_of_week_iso_remapUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact date_day_of_week_iso_remap.rewriteGroupBy
    in_name out_name pre post input

theorem date_day_of_week_iso_remap_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name DateDayInput]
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
                date_day_of_week_iso_remapBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose date_day_of_week_iso_remapUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact date_day_of_week_iso_remap.rewriteDropDuplicates
    in_name key_name pre post input

end LeanDBProof
