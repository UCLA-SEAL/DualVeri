import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

abbrev IntArrayExcept2CardinalityInput := Int × Int × Int × Int

def int_array_except2_cardinalityBuiltin :
    Expr IntArrayExcept2CardinalityInput Int :=
  let a : Expr IntArrayExcept2CardinalityInput Int := Expr.fst
  let b : Expr IntArrayExcept2CardinalityInput Int :=
    Expr.snd.compose Expr.fst
  let c : Expr IntArrayExcept2CardinalityInput Int :=
    Expr.snd.compose (Expr.snd.compose Expr.fst)
  let d : Expr IntArrayExcept2CardinalityInput Int :=
    Expr.snd.compose (Expr.snd.compose Expr.snd)
  (Expr.arrayExcept
      (Expr.consArr a (Expr.consArr b Expr.nilArr))
      (Expr.consArr c (Expr.consArr d Expr.nilArr))).compose
    (Expr.size.compose Expr.cast)

def intArrayExcept2CardinalityFun
    (x : IntArrayExcept2CardinalityInput) : Option Int :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2.1
  let d := x.2.2.2
  some (((if a != c && a != d then 1 else 0) : Int) +
    ((if b != a && b != c && b != d then 1 else 0) : Int))

def int_array_except2_cardinalityUdf :
    Expr IntArrayExcept2CardinalityInput Int :=
  Expr.udf "int_array_except2_cardinality" intArrayExcept2CardinalityFun

theorem int_array_except2_cardinality_funcEq :
    ∀ x, runExpr int_array_except2_cardinalityUdf x =
      runExpr int_array_except2_cardinalityBuiltin x := by
  intro x
  rcases x with ⟨a, b, c, d⟩
  unfold int_array_except2_cardinalityUdf intArrayExcept2CardinalityFun
  unfold int_array_except2_cardinalityBuiltin
  simp only [runExpr]
  by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hba : b = a <;> by_cases hbc : b = c <;>
    by_cases hbd : b = d
  all_goals
    subst_vars
    simp [List.eraseDups, List.eraseDupsBy_cons, Castable.cast, *]

def int_array_except2_cardinality :
    UdfPair4 Int Int Int Int Int where
  builtin := int_array_except2_cardinalityBuiltin
  udf := int_array_except2_cardinalityUdf
  funcEq := int_array_except2_cardinality_funcEq

theorem int_array_except2_cardinality_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 in_name4 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [FindCol RowSchema in_name4 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnUpdate target_name
                (((Expr.byName in_name1).pair
                      ((Expr.byName in_name2).pair
                        ((Expr.byName in_name3).pair
                          (Expr.byName in_name4)))).compose
                  int_array_except2_cardinalityBuiltin))
              Pipeline.nil +++
            post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnUpdate target_name
                (((Expr.byName in_name1).pair
                      ((Expr.byName in_name2).pair
                        ((Expr.byName in_name3).pair
                          (Expr.byName in_name4)))).compose
                  int_array_except2_cardinalityUdf))
              Pipeline.nil +++
            post)
        input := by
  exact int_array_except2_cardinality.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 in_name4 pre post input

theorem int_array_except2_cardinality_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [FindCol RowSchema in_name4 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnAdd out_name
                (((Expr.byName in_name1).pair
                      ((Expr.byName in_name2).pair
                        ((Expr.byName in_name3).pair
                          (Expr.byName in_name4)))).compose
                  int_array_except2_cardinalityBuiltin))
              Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.withColumnAdd out_name
                (((Expr.byName in_name1).pair
                      ((Expr.byName in_name2).pair
                        ((Expr.byName in_name3).pair
                          (Expr.byName in_name4)))).compose
                  int_array_except2_cardinalityUdf))
              Pipeline.nil +++ post)
        input := by
  exact int_array_except2_cardinality.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 in_name4 out_name pre post input

theorem int_array_except2_cardinality_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [FindCol RowSchema in_name4 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.select
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityBuiltin)
                  Expr.nilRow))
              Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.select
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityUdf)
                  Expr.nilRow))
              Pipeline.nil +++ post)
        input := by
  exact int_array_except2_cardinality.rewriteSelect
    in_name1 in_name2 in_name3 in_name4 out_name pre post input

theorem int_array_except2_cardinality_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [FindCol RowSchema in_name4 Int]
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
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityBuiltin)
                  ascending])
              Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.orderBy
                [SortKey.byExpr
                  (((Expr.byName in_name1).pair
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityUdf)
                  ascending])
              Pipeline.nil +++ post)
        input := by
  exact int_array_except2_cardinality.rewriteOrderBy
    in_name1 in_name2 in_name3 in_name4 ascending pre post input

theorem int_array_except2_cardinality_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [FindCol RowSchema in_name4 Int]
    [DecidableEq (Row [{ name := out_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := out_name, type := Int }] RowSchema).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.groupBy
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityBuiltin)
                  Expr.nilRow))
              Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.groupBy
                (Expr.consRow out_name
                  (((Expr.byName in_name1).pair
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityUdf)
                  Expr.nilRow))
              Pipeline.nil +++ post)
        input := by
  exact int_array_except2_cardinality.rewriteGroupBy
    in_name1 in_name2 in_name3 in_name4 out_name pre post input

theorem int_array_except2_cardinality_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 in_name4 key_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    [FindCol RowSchema in_name4 Int]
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
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityBuiltin)
                  Expr.nilRow))
              Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
              (DFOp.dropDuplicates
                (Expr.consRow key_name
                  (((Expr.byName in_name1).pair
                        ((Expr.byName in_name2).pair
                          ((Expr.byName in_name3).pair
                            (Expr.byName in_name4)))).compose
                    int_array_except2_cardinalityUdf)
                  Expr.nilRow))
              Pipeline.nil +++ post)
        input := by
  exact int_array_except2_cardinality.rewriteDropDuplicates
    in_name1 in_name2 in_name3 in_name4 key_name pre post input
