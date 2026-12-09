import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof

open PropertySkeleton.Bundle

abbrev DateDaysPlainDate := Std.Time.PlainDate

def date_days_between_by_date_subtractionBuiltin :
    Expr (DateDaysPlainDate × DateDaysPlainDate) Int :=
  Expr.dateDiff Expr.snd Expr.fst

def date_days_between_by_date_subtractionUdf :
    Expr (DateDaysPlainDate × DateDaysPlainDate) Int :=
  Expr.udf "date_days_between_by_date_subtraction" (fun p =>
    some (p.2.toDaysSinceUNIXEpoch.toInt -
      p.1.toDaysSinceUNIXEpoch.toInt))

theorem date_days_between_by_date_subtraction_funcEq :
    ∀ x,
      runExpr date_days_between_by_date_subtractionUdf x =
        runExpr date_days_between_by_date_subtractionBuiltin x := by
  intro x
  simp [date_days_between_by_date_subtractionUdf,
    date_days_between_by_date_subtractionBuiltin, runExpr]

def date_days_between_by_date_subtraction :
    UdfPair2 DateDaysPlainDate DateDaysPlainDate Int where
  builtin := date_days_between_by_date_subtractionBuiltin
  udf := date_days_between_by_date_subtractionUdf
  funcEq := date_days_between_by_date_subtraction_funcEq

theorem date_days_between_by_date_subtraction_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (target_name in_name1 in_name2 : ColName)
    {τ : Type} [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 DateDaysPlainDate]
    [FindCol RowSchema in_name2 DateDaysPlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            date_days_between_by_date_subtractionBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            date_days_between_by_date_subtractionUdf))
        Pipeline.nil +++ post)
      input := by
  exact date_days_between_by_date_subtraction.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem date_days_between_by_date_subtraction_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 DateDaysPlainDate]
    [FindCol RowSchema in_name2 DateDaysPlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            date_days_between_by_date_subtractionBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            date_days_between_by_date_subtractionUdf))
        Pipeline.nil +++ post)
      input := by
  exact date_days_between_by_date_subtraction.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem date_days_between_by_date_subtraction_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 DateDaysPlainDate]
    [FindCol RowSchema in_name2 DateDaysPlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Int }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact date_days_between_by_date_subtraction.rewriteSelect
    in_name1 in_name2 out_name pre post input

theorem date_days_between_by_date_subtraction_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 DateDaysPlainDate]
    [FindCol RowSchema in_name2 DateDaysPlainDate]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionBuiltin)
            ascending])
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionUdf)
            ascending])
        Pipeline.nil +++ post)
      input := by
  exact date_days_between_by_date_subtraction.rewriteOrderBy
    in_name1 in_name2 ascending pre post input

theorem date_days_between_by_date_subtraction_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 DateDaysPlainDate]
    [FindCol RowSchema in_name2 DateDaysPlainDate]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact date_days_between_by_date_subtraction.rewriteGroupBy
    in_name1 in_name2 out_name pre post input

theorem date_days_between_by_date_subtraction_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 DateDaysPlainDate]
    [FindCol RowSchema in_name2 DateDaysPlainDate]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              date_days_between_by_date_subtractionUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact date_days_between_by_date_subtraction.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input

end LeanDBProof
