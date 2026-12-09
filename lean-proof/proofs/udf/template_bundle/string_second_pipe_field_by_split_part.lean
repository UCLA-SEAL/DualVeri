import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_second_pipe_field_by_split_partBuiltin :
    Expr String String :=
  Expr.arrayJoin
    (Expr.transform
      (Expr.slice
        (Expr.split Expr.id (Expr.lit "|"))
        (Expr.lit 1)
        (Expr.lit 1))
      Expr.id)
    ""
    none

def string_second_pipe_field_by_split_partLambda (x : String) : Option String :=
  match x.splitOn "|" with
  | _ :: y :: _ => some y
  | _ => some ""

noncomputable def string_second_pipe_field_by_split_partUdf :
    Expr String String :=
  Expr.udf
    "string_second_pipe_field_by_split_part"
    string_second_pipe_field_by_split_partLambda

theorem string_second_pipe_field_by_split_part_funcEq :
    ∀ x,
      runExpr string_second_pipe_field_by_split_partUdf x =
        runExpr string_second_pipe_field_by_split_partBuiltin x := by
  intro x
  simp [string_second_pipe_field_by_split_partUdf,
    string_second_pipe_field_by_split_partBuiltin,
    string_second_pipe_field_by_split_partLambda,
    runExpr.eq_def]
  cases h : x.splitOn "|" with
  | nil => simp
  | cons a t =>
      cases t with
      | nil => simp
      | cons y ys => simp

noncomputable def string_second_pipe_field_by_split_part :
    UdfPair String String where
  builtin := string_second_pipe_field_by_split_partBuiltin
  udf := string_second_pipe_field_by_split_partUdf
  funcEq := string_second_pipe_field_by_split_part_funcEq

theorem string_second_pipe_field_by_split_part_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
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
              string_second_pipe_field_by_split_part.builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_second_pipe_field_by_split_part.udf))
          Pipeline.nil +++
        post)
      input := by
  exact string_second_pipe_field_by_split_part.rewriteWithColumnUpdate
    col_name pre post input

theorem string_second_pipe_field_by_split_part_rewriteWithColumnAdd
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
              string_second_pipe_field_by_split_part.builtin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_second_pipe_field_by_split_part.udf))
          Pipeline.nil +++
        post)
      input := by
  exact string_second_pipe_field_by_split_part.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_second_pipe_field_by_split_part_rewriteSelect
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
                string_second_pipe_field_by_split_part.builtin)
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
                string_second_pipe_field_by_split_part.udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_second_pipe_field_by_split_part.rewriteSelect
    in_name out_name pre post input

theorem string_second_pipe_field_by_split_part_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name String]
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
                string_second_pipe_field_by_split_part.builtin)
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
                string_second_pipe_field_by_split_part.udf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_second_pipe_field_by_split_part.rewriteOrderBy
    in_name ascending pre post input

theorem string_second_pipe_field_by_split_part_rewriteGroupBy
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
                string_second_pipe_field_by_split_part.builtin)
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
                string_second_pipe_field_by_split_part.udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_second_pipe_field_by_split_part.rewriteGroupBy
    in_name out_name pre post input

theorem string_second_pipe_field_by_split_part_rewriteDropDuplicates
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
                string_second_pipe_field_by_split_part.builtin)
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
                string_second_pipe_field_by_split_part.udf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_second_pipe_field_by_split_part.rewriteDropDuplicates
    in_name key_name pre post input
