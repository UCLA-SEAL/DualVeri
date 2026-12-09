import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def date_quarter_by_month_arithmeticBuiltin :
    Expr Std.Time.PlainDate Int :=
  Expr.quarter

noncomputable def date_quarter_by_month_arithmeticUdf :
    Expr Std.Time.PlainDate Int :=
  Expr.udf "date_quarter_by_month_arithmetic" (fun x => some x.quarter.val)

theorem date_quarter_by_month_arithmetic_funcEq :
    ∀ x : Std.Time.PlainDate,
      runExpr date_quarter_by_month_arithmeticUdf x =
        runExpr date_quarter_by_month_arithmeticBuiltin x := by
  intro x
  rfl

noncomputable def date_quarter_by_month_arithmetic :
    UdfPair Std.Time.PlainDate Int where
  builtin := date_quarter_by_month_arithmeticBuiltin
  udf := date_quarter_by_month_arithmeticUdf
  funcEq := date_quarter_by_month_arithmetic_funcEq

theorem date_quarter_by_month_arithmetic_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName)
    [FindCol RowSchema col_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose
            date_quarter_by_month_arithmeticBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate col_name
          ((Expr.byName col_name).compose date_quarter_by_month_arithmeticUdf))
        Pipeline.nil +++ post) input := by
  exact date_quarter_by_month_arithmetic.rewriteWithColumnUpdate col_name pre
    post input

theorem date_quarter_by_month_arithmetic_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose date_quarter_by_month_arithmeticBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          ((Expr.byName in_name).compose date_quarter_by_month_arithmeticUdf))
        Pipeline.nil +++ post) input := by
  exact date_quarter_by_month_arithmetic.rewriteWithColumnAdd in_name out_name
    pre post input

theorem date_quarter_by_month_arithmetic_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticBuiltin)
            Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticUdf)
            Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact date_quarter_by_month_arithmetic.rewriteSelect in_name out_name pre
    post input

theorem date_quarter_by_month_arithmetic_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name Std.Time.PlainDate]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticBuiltin)
            ascending]) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticUdf)
            ascending]) Pipeline.nil +++ post) input := by
  exact date_quarter_by_month_arithmetic.rewriteOrderBy in_name ascending pre
    post input

theorem date_quarter_by_month_arithmetic_rewriteGroupBy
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
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticBuiltin)
            Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticUdf)
            Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact date_quarter_by_month_arithmetic.rewriteGroupBy in_name out_name pre
    post input

theorem date_quarter_by_month_arithmetic_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticBuiltin)
            Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            ((Expr.byName in_name).compose date_quarter_by_month_arithmeticUdf)
            Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact date_quarter_by_month_arithmetic.rewriteDropDuplicates in_name key_name
    pre post input
