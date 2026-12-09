import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_greatest_null_skippingBuiltin :
    Expr (Int × Int) Int :=
  Expr.greatest Expr.fst Expr.snd

def int_greatest_null_skippingUdf : Expr (Int × Int) Int :=
  Expr.udf "int_greatest_null_skipping" (fun p : Int × Int =>
    some (if p.1 >= p.2 then p.1 else p.2))

theorem int_greatest_null_skipping_funcEq :
    ∀ p, runExpr int_greatest_null_skippingUdf p =
      runExpr int_greatest_null_skippingBuiltin p := by
  intro p
  cases p with
  | mk x y =>
    unfold int_greatest_null_skippingUdf
    unfold int_greatest_null_skippingBuiltin
    change some (if y ≤ x then x else y) = some (max x y)
    by_cases hyx : y ≤ x
    · simp [hyx]
    · have hxy : x ≤ y := le_of_not_ge hyx
      simp [hyx, max_eq_right hxy]

noncomputable def int_greatest_null_skipping : UdfPair2 Int Int Int where
  builtin := int_greatest_null_skippingBuiltin
  udf := int_greatest_null_skippingUdf
  funcEq := int_greatest_null_skipping_funcEq

theorem int_greatest_null_skipping_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            int_greatest_null_skippingBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            int_greatest_null_skippingUdf))
        Pipeline.nil +++ post) input := by
  exact int_greatest_null_skipping.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem int_greatest_null_skipping_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            int_greatest_null_skippingBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
            int_greatest_null_skippingUdf))
        Pipeline.nil +++ post) input := by
  exact int_greatest_null_skipping.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem int_greatest_null_skipping_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Int }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_greatest_null_skippingBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_greatest_null_skippingUdf)
            Expr.nilRow))
        Pipeline.nil +++ post) input := by
  exact int_greatest_null_skipping.rewriteSelect
    in_name1 in_name2 out_name pre post input

theorem int_greatest_null_skipping_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_greatest_null_skippingBuiltin)
            ascending])
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_greatest_null_skippingUdf)
            ascending])
        Pipeline.nil +++ post) input := by
  exact int_greatest_null_skipping.rewriteOrderBy
    in_name1 in_name2 ascending pre post input

theorem int_greatest_null_skipping_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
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
              int_greatest_null_skippingBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_greatest_null_skippingUdf)
            Expr.nilRow))
        Pipeline.nil +++ post) input := by
  exact int_greatest_null_skipping.rewriteGroupBy
    in_name1 in_name2 out_name pre post input

theorem int_greatest_null_skipping_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_greatest_null_skippingBuiltin)
            Expr.nilRow))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_greatest_null_skippingUdf)
            Expr.nilRow))
        Pipeline.nil +++ post) input := by
  exact int_greatest_null_skipping.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input
