import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_second_non_null3_by_array_compactBuiltin :
    Expr (Int × (Int × Int)) Int :=
  Expr.snd.compose Expr.fst

noncomputable def int_second_non_null3_by_array_compactUdf :
    Expr (Int × (Int × Int)) Int :=
  Expr.udf "int_second_non_null3_by_array_compact" (fun xyz =>
    let xs : List Int := [xyz.1, xyz.2.1, xyz.2.2]
    if xs.length < 2 then
      none
    else
      xs[1]?)

theorem int_second_non_null3_by_array_compact_funcEq :
    ∀ x, runExpr int_second_non_null3_by_array_compactUdf x =
      runExpr int_second_non_null3_by_array_compactBuiltin x := by
  intro x
  cases x with
  | mk a yz =>
    cases yz with
    | mk b c =>
      rfl

noncomputable def int_second_non_null3_by_array_compact :
    UdfPair3 Int Int Int Int where
  builtin := int_second_non_null3_by_array_compactBuiltin
  udf := int_second_non_null3_by_array_compactUdf
  funcEq := int_second_non_null3_by_array_compact_funcEq

theorem int_second_non_null3_by_array_compact_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_second_non_null3_by_array_compactBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_second_non_null3_by_array_compactUdf))
        Pipeline.nil +++ post)
      input := by
  exact int_second_non_null3_by_array_compact.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem int_second_non_null3_by_array_compact_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_second_non_null3_by_array_compactBuiltin))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_second_non_null3_by_array_compactUdf))
        Pipeline.nil +++ post)
      input := by
  exact int_second_non_null3_by_array_compact.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_second_non_null3_by_array_compact_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact int_second_non_null3_by_array_compact.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_second_non_null3_by_array_compact_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactBuiltin))
            ascending])
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            ((((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactUdf))
            ascending])
        Pipeline.nil +++ post)
      input := by
  exact int_second_non_null3_by_array_compact.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem int_second_non_null3_by_array_compact_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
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
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact int_second_non_null3_by_array_compact.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_second_non_null3_by_array_compact_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
              int_second_non_null3_by_array_compactUdf)
            Expr.nilRow))
        Pipeline.nil +++ post)
      input := by
  exact int_second_non_null3_by_array_compact.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input
