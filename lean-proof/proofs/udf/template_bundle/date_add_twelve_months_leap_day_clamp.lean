import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle
open Std.Time

noncomputable section

noncomputable def date_add_twelve_months_leap_day_clampBuiltin :
    Expr PlainDate PlainDate :=
  Expr.when
    (Expr.le (Expr.compose Expr.id Expr.year) (Expr.lit (9998 : Int)))
    (Expr.addMonths Expr.id (Expr.lit (12 : Int)))
    Expr.null

noncomputable def date_add_twelve_months_leap_day_clampUdf :
    Expr PlainDate PlainDate :=
  Expr.udf "date_add_twelve_months_leap_day_clamp" fun x =>
    if x.year.toInt >= 9999 then
      none
    else
      some (x.addMonthsSpark 12)

theorem date_add_twelve_months_leap_day_clamp_funcEq :
    ∀ x,
      runExpr date_add_twelve_months_leap_day_clampUdf x =
        runExpr date_add_twelve_months_leap_day_clampBuiltin x := by
  intro x
  simp [date_add_twelve_months_leap_day_clampUdf,
    date_add_twelve_months_leap_day_clampBuiltin, runExpr, Int.compare_eq_lt]
  by_cases hc : x.year.toInt < 9998 ∨ x.year.toInt = 9998
  · simp [hc]
    omega
  · simp [hc]
    omega

noncomputable def date_add_twelve_months_leap_day_clamp :
    UdfPair PlainDate PlainDate where
  builtin := date_add_twelve_months_leap_day_clampBuiltin
  udf := date_add_twelve_months_leap_day_clampUdf
  funcEq := date_add_twelve_months_leap_day_clamp_funcEq

theorem date_add_twelve_months_leap_day_clamp_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof PlainDate)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            date_add_twelve_months_leap_day_clampBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            date_add_twelve_months_leap_day_clampUdf))
        Pipeline.nil +++ post) input := by
  exact date_add_twelve_months_leap_day_clamp.rewriteWithColumnUpdate
    col_name pre post input

theorem date_add_twelve_months_leap_day_clamp_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := PlainDate }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampUdf))
        Pipeline.nil +++ post) input := by
  exact date_add_twelve_months_leap_day_clamp.rewriteWithColumnAdd
    in_name out_name pre post input

theorem date_add_twelve_months_leap_day_clamp_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat
      [{ name := out_name, type := PlainDate }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampBuiltin)
          Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampUdf)
          Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact date_add_twelve_months_leap_day_clamp.rewriteSelect
    in_name out_name pre post input

theorem date_add_twelve_months_leap_day_clamp_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name PlainDate]
    [Ord PlainDate] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampBuiltin) ascending])
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampUdf) ascending])
        Pipeline.nil +++ post) input := by
  exact date_add_twelve_months_leap_day_clamp.rewriteOrderBy
    in_name ascending pre post input

theorem date_add_twelve_months_leap_day_clamp_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name PlainDate]
    [DecidableEq (Row [{ name := out_name, type := PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := PlainDate }]
        RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampBuiltin)
          Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampUdf)
          Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact date_add_twelve_months_leap_day_clamp.rewriteGroupBy
    in_name out_name pre post input

theorem date_add_twelve_months_leap_day_clamp_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name PlainDate]
    [DecidableEq (Row [{ name := key_name, type := PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampBuiltin)
          Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          ((Expr.byName in_name).compose
            date_add_twelve_months_leap_day_clampUdf)
          Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact date_add_twelve_months_leap_day_clamp.rewriteDropDuplicates
    in_name key_name pre post input

end
