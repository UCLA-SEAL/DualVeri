import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_l_pad_zero_width7_truncateBuiltin : Expr String String :=
  Expr.lpad Expr.id (Expr.lit 7) (Expr.lit "0")

noncomputable def string_l_pad_zero_width7_truncateUdf : Expr String String :=
  Expr.udf "string_l_pad_zero_width7_truncate" fun x =>
    some (String.lpad x 7 "0")

theorem string_l_pad_zero_width7_truncate_funcEq :
    ∀ x, runExpr string_l_pad_zero_width7_truncateUdf x =
      runExpr string_l_pad_zero_width7_truncateBuiltin x := by
  intro x
  rfl

noncomputable def string_l_pad_zero_width7_truncate : UdfPair String String where
  builtin := string_l_pad_zero_width7_truncateBuiltin
  udf := string_l_pad_zero_width7_truncateUdf
  funcEq := string_l_pad_zero_width7_truncate_funcEq

theorem string_l_pad_zero_width7_truncate_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type} (col_name : ColName)
    [FindCol RowSchema col_name String]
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
                string_l_pad_zero_width7_truncateBuiltin))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate col_name
              ((Expr.byName col_name).compose
                string_l_pad_zero_width7_truncateUdf))
            Pipeline.nil +++ post)
        input := by
  exact string_l_pad_zero_width7_truncate.rewriteWithColumnUpdate
    col_name pre post input

theorem string_l_pad_zero_width7_truncate_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
                string_l_pad_zero_width7_truncateBuiltin))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              ((Expr.byName in_name).compose
                string_l_pad_zero_width7_truncateUdf))
            Pipeline.nil +++ post)
        input := by
  exact string_l_pad_zero_width7_truncate.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_l_pad_zero_width7_truncate_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
                  string_l_pad_zero_width7_truncateBuiltin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  string_l_pad_zero_width7_truncateUdf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input := by
  exact string_l_pad_zero_width7_truncate.rewriteSelect
    in_name out_name pre post input

theorem string_l_pad_zero_width7_truncate_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name String] [Ord String] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose
                  string_l_pad_zero_width7_truncateBuiltin)
                ascending])
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                ((Expr.byName in_name).compose
                  string_l_pad_zero_width7_truncateUdf)
                ascending])
            Pipeline.nil +++ post)
        input := by
  exact string_l_pad_zero_width7_truncate.rewriteOrderBy
    in_name ascending pre post input

theorem string_l_pad_zero_width7_truncate_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
                  string_l_pad_zero_width7_truncateBuiltin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                ((Expr.byName in_name).compose
                  string_l_pad_zero_width7_truncateUdf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input := by
  exact string_l_pad_zero_width7_truncate.rewriteGroupBy
    in_name out_name pre post input

theorem string_l_pad_zero_width7_truncate_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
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
                  string_l_pad_zero_width7_truncateBuiltin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                ((Expr.byName in_name).compose
                  string_l_pad_zero_width7_truncateUdf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input := by
  exact string_l_pad_zero_width7_truncate.rewriteDropDuplicates
    in_name key_name pre post input
