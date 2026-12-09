import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_array_min3_null_skippingBuiltin :
    Expr (Int × Int × Int) Int :=
  Expr.least
    (Expr.fst : Expr (Int × Int × Int) Int)
    (Expr.least
      ((Expr.snd : Expr (Int × Int × Int) (Int × Int)).compose
        (Expr.fst : Expr (Int × Int) Int))
      ((Expr.snd : Expr (Int × Int × Int) (Int × Int)).compose
        (Expr.snd : Expr (Int × Int) Int)))

noncomputable def int_array_min3_null_skippingUdf :
    Expr (Int × Int × Int) Int :=
  Expr.udf "int_array_min3_null_skipping" fun p =>
    some (min p.1 (min p.2.1 p.2.2))

theorem int_array_min3_null_skipping_funcEq :
    ∀ p, runExpr int_array_min3_null_skippingUdf p =
      runExpr int_array_min3_null_skippingBuiltin p := by
  intro p
  cases p with
  | mk x yz =>
    cases yz with
    | mk y z =>
      rfl

noncomputable def int_array_min3_null_skipping :
    UdfPair3 Int Int Int Int where
  builtin := int_array_min3_null_skippingBuiltin
  udf := int_array_min3_null_skippingUdf
  funcEq := int_array_min3_null_skipping_funcEq

theorem int_array_min3_null_skipping_withColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_array_min3_null_skippingBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_array_min3_null_skippingUdf))
          Pipeline.nil +++ post)
      input :=
  int_array_min3_null_skipping.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem int_array_min3_null_skipping_withColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_array_min3_null_skippingBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_array_min3_null_skippingUdf))
          Pipeline.nil +++ post)
      input :=
  int_array_min3_null_skipping.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_array_min3_null_skipping_select
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_array_min3_null_skippingBuiltin)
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
                  int_array_min3_null_skippingUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_array_min3_null_skipping.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_array_min3_null_skipping_orderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int] (ascending : Bool)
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
                  int_array_min3_null_skippingBuiltin)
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
                  int_array_min3_null_skippingUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  int_array_min3_null_skipping.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem int_array_min3_null_skipping_groupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post :
      Pipeline
        (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
        PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_array_min3_null_skippingBuiltin)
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
                  int_array_min3_null_skippingUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_array_min3_null_skipping.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_array_min3_null_skipping_dropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 Int] [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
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
                  int_array_min3_null_skippingBuiltin)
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
                  int_array_min3_null_skippingUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  int_array_min3_null_skipping.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input
