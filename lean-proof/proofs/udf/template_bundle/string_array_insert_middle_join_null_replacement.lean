import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_array_insert_middle_join_null_replacementBuiltin :
    Expr (String × String × String) String :=
  Expr.arrayJoin
    (Expr.arrayInsert
      (Expr.consArr Expr.fst
        (Expr.consArr (Expr.snd.compose Expr.snd) Expr.nilArr))
      2
      (Expr.snd.compose Expr.fst))
    "|"
    (some "<NULL>")

noncomputable def string_array_insert_middle_join_null_replacementUdf :
    Expr (String × String × String) String :=
  Expr.udf "string_array_insert_middle_join_null_replacement" (fun x =>
    some (x.1 ++ "|" ++ x.2.1 ++ "|" ++ x.2.2))

theorem string_array_insert_middle_join_null_replacement_funcEq :
    ∀ x,
      runExpr string_array_insert_middle_join_null_replacementUdf x =
        runExpr string_array_insert_middle_join_null_replacementBuiltin x := by
  intro x
  unfold string_array_insert_middle_join_null_replacementUdf
  unfold string_array_insert_middle_join_null_replacementBuiltin
  rfl

noncomputable def string_array_insert_middle_join_null_replacement :
    UdfPair3 String String String String where
  builtin := string_array_insert_middle_join_null_replacementBuiltin
  udf := string_array_insert_middle_join_null_replacementUdf
  funcEq := string_array_insert_middle_join_null_replacement_funcEq

abbrev string_array_insert_middle_join_null_replacementInput
    {RowSchema : Schema} (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String] :
    Expr (Row RowSchema) (String × String × String) :=
  (Expr.byName in_name1).pair
    ((Expr.byName in_name2).pair (Expr.byName in_name3))

theorem string_array_insert_middle_join_null_replacement_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat (Schema.replaceAt FindCol.proof String)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            ((string_array_insert_middle_join_null_replacementInput
              in_name1 in_name2 in_name3).compose
              string_array_insert_middle_join_null_replacementBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            ((string_array_insert_middle_join_null_replacementInput
              in_name1 in_name2 in_name3).compose
              string_array_insert_middle_join_null_replacementUdf))
          Pipeline.nil +++ post)
      input :=
  string_array_insert_middle_join_null_replacement.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem string_array_insert_middle_join_null_replacement_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := String }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((string_array_insert_middle_join_null_replacementInput
              in_name1 in_name2 in_name3).compose
              string_array_insert_middle_join_null_replacementBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((string_array_insert_middle_join_null_replacementInput
              in_name1 in_name2 in_name3).compose
              string_array_insert_middle_join_null_replacementUdf))
          Pipeline.nil +++ post)
      input :=
  string_array_insert_middle_join_null_replacement.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem string_array_insert_middle_join_null_replacement_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [FindCol RowSchema in_name3 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := String }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_array_insert_middle_join_null_replacement.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem string_array_insert_middle_join_null_replacement_rewriteOrderBy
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
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  string_array_insert_middle_join_null_replacement.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem string_array_insert_middle_join_null_replacement_rewriteGroupBy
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
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_array_insert_middle_join_null_replacement.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem string_array_insert_middle_join_null_replacement_rewriteDropDuplicates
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
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((string_array_insert_middle_join_null_replacementInput
                in_name1 in_name2 in_name3).compose
                string_array_insert_middle_join_null_replacementUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_array_insert_middle_join_null_replacement.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input
