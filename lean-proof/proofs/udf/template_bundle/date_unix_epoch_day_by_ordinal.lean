import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def date_unix_epoch_day_by_ordinalBuiltin :
    Expr Std.Time.PlainDate Int :=
  Expr.unixDate

noncomputable def date_unix_epoch_day_by_ordinalUdfFn
    (x : Std.Time.PlainDate) : Option Int :=
  some x.toDaysSinceUNIXEpoch.val

noncomputable def date_unix_epoch_day_by_ordinalUdf :
    Expr Std.Time.PlainDate Int :=
  Expr.udf "date_unix_epoch_day_by_ordinal"
    date_unix_epoch_day_by_ordinalUdfFn

theorem date_unix_epoch_day_by_ordinal_funcEq :
    ∀ x,
      runExpr date_unix_epoch_day_by_ordinalUdf x =
        runExpr date_unix_epoch_day_by_ordinalBuiltin x := by
  intro x
  rfl

noncomputable def date_unix_epoch_day_by_ordinal :
    UdfPair Std.Time.PlainDate Int where
  builtin := date_unix_epoch_day_by_ordinalBuiltin
  udf := date_unix_epoch_day_by_ordinalUdf
  funcEq := date_unix_epoch_day_by_ordinal_funcEq

theorem date_unix_epoch_day_by_ordinal_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnUpdate col_name
                ((Expr.byName col_name).compose
                  date_unix_epoch_day_by_ordinalBuiltin))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnUpdate col_name
                ((Expr.byName col_name).compose
                  date_unix_epoch_day_by_ordinalUdf))
              Pipeline.nil +++
            post)
        input :=
  date_unix_epoch_day_by_ordinal.rewriteWithColumnUpdate col_name pre post input

theorem date_unix_epoch_day_by_ordinal_rewriteWithColumnAdd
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
                  date_unix_epoch_day_by_ordinalBuiltin))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnAdd out_name
                ((Expr.byName in_name).compose
                  date_unix_epoch_day_by_ordinalUdf))
              Pipeline.nil +++
            post)
        input :=
  date_unix_epoch_day_by_ordinal.rewriteWithColumnAdd in_name out_name pre post input

theorem date_unix_epoch_day_by_ordinal_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName)
    [FindCol RowSchema in_name Std.Time.PlainDate]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Int }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.select
                (Expr.consRow out_name
                  ((Expr.byName in_name).compose
                    date_unix_epoch_day_by_ordinalBuiltin)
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
                    date_unix_epoch_day_by_ordinalUdf)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input :=
  date_unix_epoch_day_by_ordinal.rewriteSelect in_name out_name pre post input

theorem date_unix_epoch_day_by_ordinal_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name Std.Time.PlainDate]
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
                    date_unix_epoch_day_by_ordinalBuiltin)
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
                    date_unix_epoch_day_by_ordinalUdf)
                  ascending])
              Pipeline.nil +++
            post)
        input :=
  date_unix_epoch_day_by_ordinal.rewriteOrderBy in_name ascending pre post input

theorem date_unix_epoch_day_by_ordinal_rewriteGroupBy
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
                    date_unix_epoch_day_by_ordinalBuiltin)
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
                    date_unix_epoch_day_by_ordinalUdf)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input :=
  date_unix_epoch_day_by_ordinal.rewriteGroupBy in_name out_name pre post input

theorem date_unix_epoch_day_by_ordinal_rewriteDropDuplicates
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
                    date_unix_epoch_day_by_ordinalBuiltin)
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
                    date_unix_epoch_day_by_ordinalUdf)
                  Expr.nilRow))
              Pipeline.nil +++
            post)
        input :=
  date_unix_epoch_day_by_ordinal.rewriteDropDuplicates in_name key_name pre post
    input
