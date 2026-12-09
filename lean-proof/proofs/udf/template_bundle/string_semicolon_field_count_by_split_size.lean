import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_semicolon_field_count_by_split_sizeBuiltin : Expr String Int :=
  Expr.compose (Expr.split Expr.id (Expr.lit ";"))
    (Expr.compose Expr.size Expr.cast)

def string_semicolon_field_count_by_split_sizeUdf : Expr String Int :=
  Expr.udf "string_semicolon_field_count_by_split_size"
    (fun x => some ((x.splitOn ";").length : Int))

theorem string_semicolon_field_count_by_split_size_funcEq : ∀ x,
    runExpr string_semicolon_field_count_by_split_sizeUdf x =
      runExpr string_semicolon_field_count_by_split_sizeBuiltin x := by
  intro x
  rfl

noncomputable def string_semicolon_field_count_by_split_size : UdfPair String Int where
  builtin := string_semicolon_field_count_by_split_sizeBuiltin
  udf := string_semicolon_field_count_by_split_sizeUdf
  funcEq := string_semicolon_field_count_by_split_size_funcEq

theorem string_semicolon_field_count_by_split_size_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type} (col_name : ColName)
    [FindCol RowSchema col_name String]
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
              string_semicolon_field_count_by_split_size.builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_semicolon_field_count_by_split_size.udf))
          Pipeline.nil +++
        post)
      input := by
  exact string_semicolon_field_count_by_split_size.rewriteWithColumnUpdate
    col_name pre post input

theorem string_semicolon_field_count_by_split_size_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
              string_semicolon_field_count_by_split_size.builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_semicolon_field_count_by_split_size.udf))
          Pipeline.nil +++
        post)
      input := by
  exact string_semicolon_field_count_by_split_size.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_semicolon_field_count_by_split_size_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_semicolon_field_count_by_split_size.builtin)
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
                string_semicolon_field_count_by_split_size.udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_semicolon_field_count_by_split_size.rewriteSelect
    in_name out_name pre post input

theorem string_semicolon_field_count_by_split_size_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type} (in_name : ColName)
    [FindCol RowSchema in_name String] [Ord Int] (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                string_semicolon_field_count_by_split_size.builtin)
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
                string_semicolon_field_count_by_split_size.udf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_semicolon_field_count_by_split_size.rewriteOrderBy
    in_name ascending pre post input

theorem string_semicolon_field_count_by_split_size_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.grouped [{ name := out_name, type := Int }]
      RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_semicolon_field_count_by_split_size.builtin)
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
                string_semicolon_field_count_by_split_size.udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_semicolon_field_count_by_split_size.rewriteGroupBy
    in_name out_name pre post input

theorem string_semicolon_field_count_by_split_size_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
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
                string_semicolon_field_count_by_split_size.builtin)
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
                string_semicolon_field_count_by_split_size.udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_semicolon_field_count_by_split_size.rewriteDropDuplicates
    in_name key_name pre post input
