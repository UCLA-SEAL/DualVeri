import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle
open Std.Time

noncomputable abbrev date_add_seventeen_days_by_ordinal_boundedCutoff :
    PlainDate :=
  (PlainDate.ofInts 9999 12 14).get!

noncomputable def date_add_seventeen_days_by_ordinal_boundedBuiltin :
    Expr PlainDate PlainDate :=
  Expr.when
    (Expr.le Expr.id
      (Expr.makeDate (Expr.lit 9999) (Expr.lit 12) (Expr.lit 14)))
    (Expr.dateAdd Expr.id (Expr.lit 17))
    Expr.null

noncomputable def date_add_seventeen_days_by_ordinal_boundedUdf :
    Expr PlainDate PlainDate :=
  Expr.udf "date_add_seventeen_days_by_ordinal_bounded" fun x => do
    let b ← PlainDate.ofInts 9999 12 14
    let c := compare x b == Ordering.lt || compare x b == Ordering.eq
    if c then
      some (PlainDate.addDaysInt x 17)
    else
      none

theorem date_add_seventeen_days_by_ordinal_bounded_funcEq :
    ∀ x, runExpr date_add_seventeen_days_by_ordinal_boundedUdf x =
      runExpr date_add_seventeen_days_by_ordinal_boundedBuiltin x := by
  intro x
  unfold date_add_seventeen_days_by_ordinal_boundedUdf
  unfold date_add_seventeen_days_by_ordinal_boundedBuiltin
  simp only [runExpr]
  rfl

noncomputable def date_add_seventeen_days_by_ordinal_bounded :
    UdfPair PlainDate PlainDate where
  builtin := date_add_seventeen_days_by_ordinal_boundedBuiltin
  udf := date_add_seventeen_days_by_ordinal_boundedUdf
  funcEq := date_add_seventeen_days_by_ordinal_bounded_funcEq

theorem date_add_seventeen_days_by_ordinal_bounded_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type} (col_name : ColName)
    [FindCol RowSchema col_name PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof PlainDate)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_add_seventeen_days_by_ordinal_boundedBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              date_add_seventeen_days_by_ordinal_boundedUdf))
          Pipeline.nil +++
        post)
      input := by
  exact date_add_seventeen_days_by_ordinal_bounded.rewriteWithColumnUpdate
    col_name pre post input

theorem date_add_seventeen_days_by_ordinal_bounded_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := PlainDate }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_add_seventeen_days_by_ordinal_boundedBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              date_add_seventeen_days_by_ordinal_boundedUdf))
          Pipeline.nil +++
        post)
      input := by
  exact date_add_seventeen_days_by_ordinal_bounded.rewriteWithColumnAdd
    in_name out_name pre post input

theorem date_add_seventeen_days_by_ordinal_bounded_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := PlainDate }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                date_add_seventeen_days_by_ordinal_boundedBuiltin)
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
                date_add_seventeen_days_by_ordinal_boundedUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact date_add_seventeen_days_by_ordinal_bounded.rewriteSelect
    in_name out_name pre post input

theorem date_add_seventeen_days_by_ordinal_bounded_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name PlainDate] [Ord PlainDate] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                date_add_seventeen_days_by_ordinal_boundedBuiltin)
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
                date_add_seventeen_days_by_ordinal_boundedUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact date_add_seventeen_days_by_ordinal_bounded.rewriteOrderBy
    in_name ascending pre post input

theorem date_add_seventeen_days_by_ordinal_bounded_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name PlainDate]
    [DecidableEq (Row [{ name := out_name, type := PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := PlainDate }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                date_add_seventeen_days_by_ordinal_boundedBuiltin)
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
                date_add_seventeen_days_by_ordinal_boundedUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact date_add_seventeen_days_by_ordinal_bounded.rewriteGroupBy
    in_name out_name pre post input

theorem date_add_seventeen_days_by_ordinal_bounded_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name PlainDate]
    [DecidableEq (Row [{ name := key_name, type := PlainDate }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                date_add_seventeen_days_by_ordinal_boundedBuiltin)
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
                date_add_seventeen_days_by_ordinal_boundedUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact date_add_seventeen_days_by_ordinal_bounded.rewriteDropDuplicates
    in_name key_name pre post input
