import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_array_join_pipe_null_replacementArray :
    Expr (String × String × String) (List (Option String)) :=
  Expr.arrayInsert
    (Expr.arrayInsert
      (Expr.arrayInsert (Expr.lit ([] : List (Option String))) 1 Expr.fst)
      2 (Expr.snd.compose Expr.fst))
    3 (Expr.snd.compose Expr.snd)

noncomputable def string_array_join_pipe_null_replacementBuiltin :
    Expr (String × String × String) String :=
  Expr.arrayJoin string_array_join_pipe_null_replacementArray "|"
    (some "<NULL>")

noncomputable def string_array_join_pipe_null_replacementUdf :
    Expr (String × String × String) String :=
  Expr.udf "string_array_join_pipe_null_replacement" fun p =>
    some (p.1 ++ "|" ++ p.2.1 ++ "|" ++ p.2.2)

theorem string_array_join_pipe_null_replacement_funcEq :
    ∀ x,
      runExpr string_array_join_pipe_null_replacementUdf x =
        runExpr string_array_join_pipe_null_replacementBuiltin x := by
  intro x
  cases x with
  | mk a yz =>
    cases yz with
    | mk b c =>
      rfl

noncomputable def string_array_join_pipe_null_replacement :
    UdfPair3 String String String String where
  builtin := string_array_join_pipe_null_replacementBuiltin
  udf := string_array_join_pipe_null_replacementUdf
  funcEq := string_array_join_pipe_null_replacement_funcEq

theorem string_array_join_pipe_null_replacement_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name String]
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                string_array_join_pipe_null_replacementBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                string_array_join_pipe_null_replacementUdf))
          Pipeline.nil +++ post)
      input := by
  simpa using
    string_array_join_pipe_null_replacement.rewriteWithColumnUpdate
      target_name in_name1 in_name2 in_name3 pre post input

theorem string_array_join_pipe_null_replacement_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                string_array_join_pipe_null_replacementBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                string_array_join_pipe_null_replacementUdf))
          Pipeline.nil +++ post)
      input := by
  simpa using
    string_array_join_pipe_null_replacement.rewriteWithColumnAdd
      in_name1 in_name2 in_name3 out_name pre post input

theorem string_array_join_pipe_null_replacement_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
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
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  simpa using
    string_array_join_pipe_null_replacement.rewriteSelect
      in_name1 in_name2 in_name3 out_name pre post input

theorem string_array_join_pipe_null_replacement_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementUdf)
              ascending])
          Pipeline.nil +++ post)
      input := by
  simpa using
    string_array_join_pipe_null_replacement.rewriteOrderBy
      in_name1 in_name2 in_name3 ascending pre post input

theorem string_array_join_pipe_null_replacement_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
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
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  simpa using
    string_array_join_pipe_null_replacement.rewriteGroupBy
      in_name1 in_name2 in_name3 out_name pre post input

theorem string_array_join_pipe_null_replacement_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    [DecidableEq (Row [{ name := key_name, type := String }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  string_array_join_pipe_null_replacementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input := by
  simpa using
    string_array_join_pipe_null_replacement.rewriteDropDuplicates
      in_name1 in_name2 in_name3 key_name pre post input
