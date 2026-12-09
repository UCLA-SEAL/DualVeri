import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def date_day_of_year_by_timetupleBuiltin :
    Expr Std.Time.PlainDate Int :=
  Expr.dayOfYear

noncomputable def date_day_of_year_by_timetupleUdf :
    Expr Std.Time.PlainDate Int :=
  Expr.udf "date_day_of_year_by_timetuple" fun x =>
    some x.dayOfYear.toInt

theorem date_day_of_year_by_timetuple_funcEq :
    ∀ x, runExpr date_day_of_year_by_timetupleUdf x =
      runExpr date_day_of_year_by_timetupleBuiltin x := by
  intro x
  rfl

noncomputable def date_day_of_year_by_timetuple :
    UdfPair Std.Time.PlainDate Int where
  builtin := date_day_of_year_by_timetupleBuiltin
  udf := date_day_of_year_by_timetupleUdf
  funcEq := date_day_of_year_by_timetuple_funcEq

theorem date_day_of_year_by_timetuple_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name Std.Time.PlainDate]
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
              date_day_of_year_by_timetupleBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_day_of_year_by_timetupleUdf))
          Pipeline.nil +++
        post)
      input := by
  exact date_day_of_year_by_timetuple.rewriteWithColumnUpdate
    col_name pre post input

theorem date_day_of_year_by_timetuple_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
              date_day_of_year_by_timetupleBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_day_of_year_by_timetupleUdf))
          Pipeline.nil +++
        post)
      input := by
  exact date_day_of_year_by_timetuple.rewriteWithColumnAdd
    in_name out_name pre post input

theorem date_day_of_year_by_timetuple_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
                date_day_of_year_by_timetupleBuiltin)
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
                date_day_of_year_by_timetupleUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact date_day_of_year_by_timetuple.rewriteSelect
    in_name out_name pre post input

theorem date_day_of_year_by_timetuple_rewriteOrderBy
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
                date_day_of_year_by_timetupleBuiltin)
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
                date_day_of_year_by_timetupleUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact date_day_of_year_by_timetuple.rewriteOrderBy
    in_name ascending pre post input

theorem date_day_of_year_by_timetuple_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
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
                date_day_of_year_by_timetupleBuiltin)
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
                date_day_of_year_by_timetupleUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact date_day_of_year_by_timetuple.rewriteGroupBy
    in_name out_name pre post input

theorem date_day_of_year_by_timetuple_rewriteDropDuplicates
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
                date_day_of_year_by_timetupleBuiltin)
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
                date_day_of_year_by_timetupleUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact date_day_of_year_by_timetuple.rewriteDropDuplicates
    in_name key_name pre post input
