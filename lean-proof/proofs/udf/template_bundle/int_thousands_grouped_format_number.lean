import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

def int_thousands_grouped_format_numberBuiltin : Expr Int String :=
  Expr.formatNumber (Expr.cast : Expr Int Rat) (Expr.lit (0 : Nat))

def int_thousands_grouped_format_numberUdf : Expr Int String :=
  Expr.udf "int_thousands_grouped_format_number" fun x : Int =>
    some (String.formatNumber (x : Rat) 0)

theorem int_thousands_grouped_format_number_funcEq :
    ∀ x, runExpr int_thousands_grouped_format_numberUdf x =
      runExpr int_thousands_grouped_format_numberBuiltin x := by
  intro x
  simp [int_thousands_grouped_format_numberUdf,
    int_thousands_grouped_format_numberBuiltin, runExpr, Castable.cast]

def int_thousands_grouped_format_number : UdfPair Int String where
  builtin := int_thousands_grouped_format_numberBuiltin
  udf := int_thousands_grouped_format_numberUdf
  funcEq := int_thousands_grouped_format_number_funcEq

theorem int_thousands_grouped_format_number_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name Int]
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
              int_thousands_grouped_format_numberBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              int_thousands_grouped_format_numberUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_thousands_grouped_format_number.rewriteWithColumnUpdate
    col_name pre post input

theorem int_thousands_grouped_format_number_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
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
              int_thousands_grouped_format_numberBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              int_thousands_grouped_format_numberUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_thousands_grouped_format_number.rewriteWithColumnAdd
    in_name out_name pre post input

theorem int_thousands_grouped_format_number_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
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
                int_thousands_grouped_format_numberBuiltin)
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
                int_thousands_grouped_format_numberUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_thousands_grouped_format_number.rewriteSelect
    in_name out_name pre post input

theorem int_thousands_grouped_format_number_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name Int]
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
                int_thousands_grouped_format_numberBuiltin)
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
                int_thousands_grouped_format_numberUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact int_thousands_grouped_format_number.rewriteOrderBy
    in_name ascending pre post input

theorem int_thousands_grouped_format_number_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name Int]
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
                int_thousands_grouped_format_numberBuiltin)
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
                int_thousands_grouped_format_numberUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_thousands_grouped_format_number.rewriteGroupBy
    in_name out_name pre post input

theorem int_thousands_grouped_format_number_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name Int]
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
                int_thousands_grouped_format_numberBuiltin)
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
                int_thousands_grouped_format_numberUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_thousands_grouped_format_number.rewriteDropDuplicates
    in_name key_name pre post input
