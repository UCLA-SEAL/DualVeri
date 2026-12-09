import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_any_zero3_by_array_containsBuiltin :
    Expr (Int × (Int × Int)) Bool :=
  Expr.arrayContains
    (Expr.consArr Expr.fst
      (Expr.consArr (Expr.snd.compose Expr.fst)
        (Expr.consArr (Expr.snd.compose Expr.snd) Expr.nilArr)))
    (Expr.lit (some (0 : Int)))

noncomputable def int_any_zero3_by_array_containsUdf :
    Expr (Int × (Int × Int)) Bool :=
  Expr.udf "int_any_zero3_by_array_contains" fun x =>
    if x.1 = 0 ∨ x.2.1 = 0 ∨ x.2.2 = 0 then
      some true
    else
      some false

theorem int_any_zero3_by_array_contains_funcEq :
    ∀ x,
      runExpr int_any_zero3_by_array_containsUdf x =
        runExpr int_any_zero3_by_array_containsBuiltin x := by
  intro x
  rcases x with ⟨x, y, z⟩
  by_cases hx : x = 0
  · simp [int_any_zero3_by_array_containsUdf,
      int_any_zero3_by_array_containsBuiltin, runExpr, hx]
  · by_cases hy : y = 0
    · simp [int_any_zero3_by_array_containsUdf,
        int_any_zero3_by_array_containsBuiltin, runExpr, hx, hy]
    · by_cases hz : z = 0
      · simp [int_any_zero3_by_array_containsUdf,
          int_any_zero3_by_array_containsBuiltin, runExpr, hx, hy, hz]
      · simp [int_any_zero3_by_array_containsUdf,
          int_any_zero3_by_array_containsBuiltin, runExpr, hx, hy, hz]

noncomputable def int_any_zero3_by_array_contains :
    UdfPair3 Int Int Int Bool where
  builtin := int_any_zero3_by_array_containsBuiltin
  udf := int_any_zero3_by_array_containsUdf
  funcEq := int_any_zero3_by_array_contains_funcEq

theorem int_any_zero3_by_array_contains_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Bool)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_any_zero3_by_array_containsBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_any_zero3_by_array_containsUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_any_zero3_by_array_contains.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem int_any_zero3_by_array_contains_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_any_zero3_by_array_containsBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_any_zero3_by_array_containsUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_any_zero3_by_array_contains.rewriteFilter
    in_name1 in_name2 in_name3 pre post input

theorem int_any_zero3_by_array_contains_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_any_zero3_by_array_containsBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair
              ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                int_any_zero3_by_array_containsUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_any_zero3_by_array_contains.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_any_zero3_by_array_contains_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Bool }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_any_zero3_by_array_containsBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_any_zero3_by_array_containsUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_any_zero3_by_array_contains.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_any_zero3_by_array_contains_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [Ord Bool]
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
                  int_any_zero3_by_array_containsBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_any_zero3_by_array_containsUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact int_any_zero3_by_array_contains.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem int_any_zero3_by_array_contains_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := out_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Bool }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_any_zero3_by_array_containsBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_any_zero3_by_array_containsUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_any_zero3_by_array_contains.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_any_zero3_by_array_contains_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 key_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [DecidableEq (Row [{ name := key_name, type := Bool }])]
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
                  int_any_zero3_by_array_containsBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair
                ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
                  int_any_zero3_by_array_containsUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_any_zero3_by_array_contains.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input
