import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof

open PropertySkeleton.Bundle

noncomputable def int_null_if_equal_sql_three_valuedBuiltin :
    Expr (Int × Int) Int :=
  Expr.when (Expr.eq Expr.fst Expr.snd) Expr.null Expr.fst

def int_null_if_equal_sql_three_valuedUdf : Expr (Int × Int) Int :=
  Expr.udf "int_null_if_equal_sql_three_valued" fun x =>
    match x with
    | (a, b) => if a = b then none else some a

theorem int_null_if_equal_sql_three_valued_funcEq :
    ∀ x, runExpr int_null_if_equal_sql_three_valuedUdf x =
      runExpr int_null_if_equal_sql_three_valuedBuiltin x := by
  intro x
  rcases x with ⟨a, b⟩
  by_cases h : a = b
  · simp [int_null_if_equal_sql_three_valuedUdf,
      int_null_if_equal_sql_three_valuedBuiltin, runExpr, h]
  · simp [int_null_if_equal_sql_three_valuedUdf,
      int_null_if_equal_sql_three_valuedBuiltin, runExpr, h]

noncomputable def int_null_if_equal_sql_three_valued : UdfPair2 Int Int Int where
  builtin := int_null_if_equal_sql_three_valuedBuiltin
  udf := int_null_if_equal_sql_three_valuedUdf
  funcEq := int_null_if_equal_sql_three_valued_funcEq

theorem int_null_if_equal_sql_three_valued_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 : ColName)
    [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat (Schema.replaceAt FindCol.proof Int)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate target_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                int_null_if_equal_sql_three_valuedBuiltin))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate target_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                int_null_if_equal_sql_three_valuedUdf))
            Pipeline.nil +++
          post)
        input := by
  exact int_null_if_equal_sql_three_valued.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem int_null_if_equal_sql_three_valued_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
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
                int_null_if_equal_sql_three_valuedBuiltin))
            Pipeline.nil +++
          post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                int_null_if_equal_sql_three_valuedUdf))
            Pipeline.nil +++
          post)
        input := by
  exact int_null_if_equal_sql_three_valued.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem int_null_if_equal_sql_three_valued_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat [{ name := out_name, type := Int }]).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                  int_null_if_equal_sql_three_valuedBuiltin)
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
                  int_null_if_equal_sql_three_valuedUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact int_null_if_equal_sql_three_valued.rewriteSelect in_name1 in_name2
    out_name pre post input

theorem int_null_if_equal_sql_three_valued_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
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
                  int_null_if_equal_sql_three_valuedBuiltin)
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
                  int_null_if_equal_sql_three_valuedUdf)
                ascending])
            Pipeline.nil +++
          post)
        input := by
  exact int_null_if_equal_sql_three_valued.rewriteOrderBy in_name1 in_name2
    ascending pre post input

theorem int_null_if_equal_sql_three_valued_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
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
                  int_null_if_equal_sql_three_valuedBuiltin)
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
                  int_null_if_equal_sql_three_valuedUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact int_null_if_equal_sql_three_valued.rewriteGroupBy in_name1 in_name2
    out_name pre post input

theorem int_null_if_equal_sql_three_valued_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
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
                  int_null_if_equal_sql_three_valuedBuiltin)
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
                  int_null_if_equal_sql_three_valuedUdf)
                Expr.nilRow))
            Pipeline.nil +++
          post)
        input := by
  exact int_null_if_equal_sql_three_valued.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input

end LeanDBProof
