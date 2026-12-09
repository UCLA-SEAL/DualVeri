import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def string_levenshtein_edit_distanceBuiltin :
    Expr (String × String) Int :=
  Expr.levenshtein Expr.fst Expr.snd

noncomputable def string_levenshtein_edit_distanceUdf :
    Expr (String × String) Int :=
  Expr.udf "string_levenshtein_edit_distance"
    (fun x => some (Int.ofNat (String.levenshteinDist x.1 x.2)))

theorem string_levenshtein_edit_distance_funcEq :
    ∀ x, runExpr string_levenshtein_edit_distanceUdf x =
      runExpr string_levenshtein_edit_distanceBuiltin x := by
  intro x
  rfl

noncomputable def string_levenshtein_edit_distance :
    UdfPair2 String String Int where
  builtin := string_levenshtein_edit_distanceBuiltin
  udf := string_levenshtein_edit_distanceUdf
  funcEq := string_levenshtein_edit_distance_funcEq

theorem string_levenshtein_edit_distance_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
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
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_levenshtein_edit_distanceBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_levenshtein_edit_distanceUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_levenshtein_edit_distance.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem string_levenshtein_edit_distance_rewriteWithColumnAdd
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
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_levenshtein_edit_distanceBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              string_levenshtein_edit_distanceUdf))
          Pipeline.nil +++
        post)
      input := by
  exact string_levenshtein_edit_distance.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem string_levenshtein_edit_distance_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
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
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.select
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_levenshtein_edit_distance.rewriteSelect
    in_name1 in_name2 out_name pre post input

theorem string_levenshtein_edit_distance_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [Ord Int]
    (ascending : Bool)
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceBuiltin)
              ascending])
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.orderBy
            [SortKey.byExpr
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact string_levenshtein_edit_distance.rewriteOrderBy
    in_name1 in_name2 ascending pre post input

theorem string_levenshtein_edit_distance_rewriteGroupBy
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
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.groupBy
            (Expr.consRow out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_levenshtein_edit_distance.rewriteGroupBy
    in_name1 in_name2 out_name pre post input

theorem string_levenshtein_edit_distance_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 String]
    [FindCol RowSchema in_name2 String]
    [DecidableEq (Row [{ name := key_name, type := Int }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceBuiltin)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                string_levenshtein_edit_distanceUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact string_levenshtein_edit_distance.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input
