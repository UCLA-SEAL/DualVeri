import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_locate_a_a_from_third_positionBuiltin :
    Expr String Int :=
  Expr.locate (Expr.lit "aa") Expr.id (Expr.lit (3 : Nat))

noncomputable def string_locate_a_a_from_third_positionUdf :
    Expr String Int :=
  Expr.udf "string_locate_a_a_from_third_position" fun x =>
    match
      List.find?
        (fun i =>
          decide (2 ≤ i) &&
            "aa".toList.isPrefixOf (List.drop i x.toList))
        (List.range (x.toList.length + 1)) with
    | some i => some (Int.ofNat (i + 1))
    | none => some 0

theorem string_locate_a_a_from_third_position_funcEq :
    ∀ x,
      runExpr string_locate_a_a_from_third_positionUdf x =
        runExpr string_locate_a_a_from_third_positionBuiltin x := by
  intro x
  change
    (match
      List.find?
        (fun i =>
          decide (2 ≤ i) &&
            "aa".toList.isPrefixOf (List.drop i x.toList))
        (List.range (x.toList.length + 1)) with
    | some i => some (Int.ofNat (i + 1))
    | none => some 0) =
      some (Int.ofNat (String.locate "aa" x 3))
  simp only [String.locate, String.reduceToList, String.length_toList,
    Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
  generalize
    List.find?
        (fun i =>
          decide (2 ≤ i) &&
            ['a', 'a'].isPrefixOf (List.drop i x.toList))
        (List.range (x.length + 1)) = r
  cases r <;> simp

noncomputable def string_locate_a_a_from_third_position :
    UdfPair String Int where
  builtin := string_locate_a_a_from_third_positionBuiltin
  udf := string_locate_a_a_from_third_positionUdf
  funcEq := string_locate_a_a_from_third_position_funcEq

theorem string_locate_a_a_from_third_position_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (col_name : ColName) [FindCol RowSchema col_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_locate_a_a_from_third_positionBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate col_name
            ((Expr.byName col_name).compose
              string_locate_a_a_from_third_positionUdf))
          Pipeline.nil +++ post)
      input :=
  string_locate_a_a_from_third_position.rewriteWithColumnUpdate
    col_name pre post input

theorem string_locate_a_a_from_third_position_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (RowSchema ⊕ [{ name := out_name, type := Int }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_locate_a_a_from_third_positionBuiltin))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            ((Expr.byName in_name).compose
              string_locate_a_a_from_third_positionUdf))
          Pipeline.nil +++ post)
      input :=
  string_locate_a_a_from_third_position.rewriteWithColumnAdd
    in_name out_name pre post input

theorem string_locate_a_a_from_third_position_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat
      [{ name := out_name, type := Int }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_locate_a_a_from_third_positionBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_locate_a_a_from_third_positionUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_locate_a_a_from_third_position.rewriteSelect
    in_name out_name pre post input

theorem string_locate_a_a_from_third_position_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name : ColName) [FindCol RowSchema in_name String] [Ord Int]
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
                string_locate_a_a_from_third_positionBuiltin)
              ascending])
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              ((Expr.byName in_name).compose
                string_locate_a_a_from_third_positionUdf)
              ascending])
          Pipeline.nil +++ post)
      input :=
  string_locate_a_a_from_third_position.rewriteOrderBy
    in_name ascending pre post input

theorem string_locate_a_a_from_third_position_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name out_name : ColName) [FindCol RowSchema in_name String]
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
              ((Expr.byName in_name).compose
                string_locate_a_a_from_third_positionBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              ((Expr.byName in_name).compose
                string_locate_a_a_from_third_positionUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_locate_a_a_from_third_position.rewriteGroupBy
    in_name out_name pre post input

theorem string_locate_a_a_from_third_position_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name key_name : ColName) [FindCol RowSchema in_name String]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                string_locate_a_a_from_third_positionBuiltin)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              ((Expr.byName in_name).compose
                string_locate_a_a_from_third_positionUdf)
              Expr.nilRow))
          Pipeline.nil +++ post)
      input :=
  string_locate_a_a_from_third_position.rewriteDropDuplicates
    in_name key_name pre post input
