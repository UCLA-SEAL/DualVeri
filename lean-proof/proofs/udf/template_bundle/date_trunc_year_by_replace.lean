import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def date_trunc_year_by_replaceBuiltin :
    Expr Std.Time.PlainDate Std.Time.PlainDate :=
  Expr.trunc "YEAR"

noncomputable def date_trunc_year_by_replaceUdf :
    Expr Std.Time.PlainDate Std.Time.PlainDate :=
  Expr.udf "date_trunc_year_by_replace" fun x =>
    Std.Time.PlainDate.truncTo x "YEAR"

theorem date_trunc_year_by_replace_funcEq :
    ∀ x, runExpr date_trunc_year_by_replaceUdf x =
      runExpr date_trunc_year_by_replaceBuiltin x := by
  intro x
  rfl

noncomputable def date_trunc_year_by_replace :
    UdfPair Std.Time.PlainDate Std.Time.PlainDate where
  builtin := date_trunc_year_by_replaceBuiltin
  udf := date_trunc_year_by_replaceUdf
  funcEq := date_trunc_year_by_replace_funcEq

theorem date_trunc_year_by_replace_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt FindCol.proof Std.Time.PlainDate)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_trunc_year_by_replaceBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose date_trunc_year_by_replaceUdf))
          Pipeline.nil +++ post)
      input := by
  exact date_trunc_year_by_replace.rewriteWithColumnUpdate col_name pre post input

theorem date_trunc_year_by_replace_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := Std.Time.PlainDate }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose date_trunc_year_by_replaceBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose date_trunc_year_by_replaceUdf))
          Pipeline.nil +++ post)
      input := by
  exact date_trunc_year_by_replace.rewriteWithColumnAdd in_name out_name pre post input

theorem date_trunc_year_by_replace_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Std.Time.PlainDate }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose date_trunc_year_by_replaceBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose date_trunc_year_by_replaceUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact date_trunc_year_by_replace.rewriteSelect in_name out_name pre post input

theorem date_trunc_year_by_replace_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    [Ord Std.Time.PlainDate]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose date_trunc_year_by_replaceBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose date_trunc_year_by_replaceUdf)
              ascending])
          Pipeline.nil +++ post)
      input := by
  exact date_trunc_year_by_replace.rewriteOrderBy in_name ascending pre post input

theorem date_trunc_year_by_replace_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    [DecidableEq (Row [{ name := out_name, type := Std.Time.PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Std.Time.PlainDate }]
        RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose date_trunc_year_by_replaceBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose date_trunc_year_by_replaceUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact date_trunc_year_by_replace.rewriteGroupBy in_name out_name pre post input

theorem date_trunc_year_by_replace_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    [DecidableEq (Row [{ name := key_name, type := Std.Time.PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose date_trunc_year_by_replaceBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose date_trunc_year_by_replaceUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  exact date_trunc_year_by_replace.rewriteDropDuplicates in_name key_name pre post input
