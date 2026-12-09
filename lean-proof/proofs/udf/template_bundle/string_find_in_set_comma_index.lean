import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_find_in_set_comma_indexBuiltin :
    Expr (String × String) Int :=
  Expr.findInSet Expr.fst Expr.snd

noncomputable def string_find_in_set_comma_indexUdf :
    Expr (String × String) Int :=
  Expr.udf "string_find_in_set_comma_index" fun x =>
    if x.1.contains ',' then
      some 0
    else
      match (x.2.splitOn ",").idxOf? x.1 with
      | some i => some ((i : Int) + 1)
      | none => some 0

theorem string_find_in_set_comma_index_funcEq :
    ∀ x, runExpr string_find_in_set_comma_indexUdf x =
      runExpr string_find_in_set_comma_indexBuiltin x := by
  intro x
  simp [string_find_in_set_comma_indexUdf,
    string_find_in_set_comma_indexBuiltin, runExpr, String.contains,
    List.idxOf?]
  rfl

noncomputable def string_find_in_set_comma_index :
    UdfPair2 String String Int where
  builtin := string_find_in_set_comma_indexBuiltin
  udf := string_find_in_set_comma_indexUdf
  funcEq := string_find_in_set_comma_index_funcEq

theorem string_find_in_set_comma_index_rewriteWithColumnUpdate
    {τ : Type} {RowSchema : Schema} {PreInput PostOutput : Type}
    (target_name in_name1 in_name2 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            string_find_in_set_comma_indexBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            string_find_in_set_comma_indexUdf))
        Pipeline.nil +++ post)
      input := by
  exact string_find_in_set_comma_index.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem string_find_in_set_comma_index_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            string_find_in_set_comma_indexBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            string_find_in_set_comma_indexUdf))
        Pipeline.nil +++ post)
      input := by
  exact string_find_in_set_comma_index.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem string_find_in_set_comma_index_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact string_find_in_set_comma_index.rewriteSelect
    in_name1 in_name2 out_name pre post input

theorem string_find_in_set_comma_index_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexBuiltin)
            ascending])
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexUdf)
            ascending])
        Pipeline.nil +++ post)
      input := by
  exact string_find_in_set_comma_index.rewriteOrderBy
    in_name1 in_name2 ascending pre post input

theorem string_find_in_set_comma_index_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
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
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact string_find_in_set_comma_index.rewriteGroupBy
    in_name1 in_name2 out_name pre post input

theorem string_find_in_set_comma_index_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_find_in_set_comma_indexUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact string_find_in_set_comma_index.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input
