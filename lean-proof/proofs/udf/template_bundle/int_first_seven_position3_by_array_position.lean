import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable section

private def int_first_seven_position3_by_array_positionArr :
    Expr (Int × (Int × Int)) (List Int) :=
  Expr.arrayCompact <|
    Expr.consArr Expr.fst <|
      Expr.consArr (Expr.snd.compose Expr.fst) <|
        Expr.consArr (Expr.snd.compose Expr.snd) Expr.nilArr

private def int_first_seven_position3_by_array_positionPos :
    Expr (Int × (Int × Int)) (Option Nat) :=
  Expr.arrayPosition int_first_seven_position3_by_array_positionArr
    (Expr.lit (7 : Int))

def int_first_seven_position3_by_array_positionBuiltin :
    Expr (Int × (Int × Int)) Int :=
  Expr.when
    (Expr.eq int_first_seven_position3_by_array_positionPos
      (Expr.lit (some 0 : Option Nat)))
    (Expr.lit (1 : Int))
    (Expr.when
      (Expr.eq int_first_seven_position3_by_array_positionPos
        (Expr.lit (some 1 : Option Nat)))
      (Expr.lit (2 : Int))
      (Expr.when
        (Expr.eq int_first_seven_position3_by_array_positionPos
          (Expr.lit (some 2 : Option Nat)))
        (Expr.lit (3 : Int))
        (Expr.lit (0 : Int))))

def int_first_seven_position3_by_array_positionFn
    (x : Int × (Int × Int)) : Option Int :=
  if x.1 == (7 : Int) then
    some 1
  else if x.2.1 == (7 : Int) then
    some 2
  else if x.2.2 == (7 : Int) then
    some 3
  else
    some 0

def int_first_seven_position3_by_array_positionUdf :
    Expr (Int × (Int × Int)) Int :=
  Expr.udf "int_first_seven_position3_by_array_position"
    int_first_seven_position3_by_array_positionFn

theorem int_first_seven_position3_by_array_position_funcEq :
    ∀ x, runExpr int_first_seven_position3_by_array_positionUdf x =
      runExpr int_first_seven_position3_by_array_positionBuiltin x := by
  intro x
  rcases x with ⟨x, y, z⟩
  by_cases hx : x = 7
  · simp [int_first_seven_position3_by_array_positionUdf,
      int_first_seven_position3_by_array_positionFn,
      int_first_seven_position3_by_array_positionBuiltin,
      int_first_seven_position3_by_array_positionPos,
      int_first_seven_position3_by_array_positionArr, runExpr,
      List.idxOf?_cons, hx]
  · by_cases hy : y = 7
    · simp [int_first_seven_position3_by_array_positionUdf,
        int_first_seven_position3_by_array_positionFn,
        int_first_seven_position3_by_array_positionBuiltin,
        int_first_seven_position3_by_array_positionPos,
        int_first_seven_position3_by_array_positionArr, runExpr,
        List.idxOf?_cons, hx, hy]
    · by_cases hz : z = 7
      · simp [int_first_seven_position3_by_array_positionUdf,
          int_first_seven_position3_by_array_positionFn,
          int_first_seven_position3_by_array_positionBuiltin,
          int_first_seven_position3_by_array_positionPos,
          int_first_seven_position3_by_array_positionArr, runExpr,
          List.idxOf?_cons, hx, hy, hz]
      · simp [int_first_seven_position3_by_array_positionUdf,
          int_first_seven_position3_by_array_positionFn,
          int_first_seven_position3_by_array_positionBuiltin,
          int_first_seven_position3_by_array_positionPos,
          int_first_seven_position3_by_array_positionArr, runExpr,
          List.idxOf?_cons, hx, hy, hz]

def int_first_seven_position3_by_array_position :
    UdfPair3 Int Int Int Int where
  builtin := int_first_seven_position3_by_array_positionBuiltin
  udf := int_first_seven_position3_by_array_positionUdf
  funcEq := int_first_seven_position3_by_array_position_funcEq

theorem int_first_seven_position3_by_array_position_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 in_name3 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt (FindCol.proof (name := target_name)) Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate target_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionUdf))
        Pipeline.nil +++ post) input := by
  exact int_first_seven_position3_by_array_position.rewriteWithColumnUpdate
    target_name in_name1 in_name2 in_name3 pre post input

theorem int_first_seven_position3_by_array_position_rewriteWithColumnAdd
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
            int_first_seven_position3_by_array_positionBuiltin))
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd out_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionUdf))
        Pipeline.nil +++ post) input := by
  exact int_first_seven_position3_by_array_position.rewriteWithColumnAdd
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_first_seven_position3_by_array_position_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 in_name3 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [FindCol RowSchema in_name3 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionBuiltin)
          Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (Expr.consRow out_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionUdf)
          Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact int_first_seven_position3_by_array_position.rewriteSelect
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_first_seven_position3_by_array_position_rewriteOrderBy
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
        (DFOp.orderBy [SortKey.byExpr
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionBuiltin) ascending])
        Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionUdf) ascending])
        Pipeline.nil +++ post) input := by
  exact int_first_seven_position3_by_array_position.rewriteOrderBy
    in_name1 in_name2 in_name3 ascending pre post input

theorem int_first_seven_position3_by_array_position_rewriteGroupBy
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
        (DFOp.groupBy (Expr.consRow out_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionBuiltin)
          Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (Expr.consRow out_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionUdf)
          Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact int_first_seven_position3_by_array_position.rewriteGroupBy
    in_name1 in_name2 in_name3 out_name pre post input

theorem int_first_seven_position3_by_array_position_rewriteDropDuplicates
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
        (DFOp.dropDuplicates (Expr.consRow key_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionBuiltin)
          Expr.nilRow)) Pipeline.nil +++ post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (Expr.consRow key_name
          (((Expr.byName in_name1).pair
            ((Expr.byName in_name2).pair (Expr.byName in_name3))).compose
            int_first_seven_position3_by_array_positionUdf)
          Expr.nilRow)) Pipeline.nil +++ post) input := by
  exact int_first_seven_position3_by_array_position.rewriteDropDuplicates
    in_name1 in_name2 in_name3 key_name pre post input

end
