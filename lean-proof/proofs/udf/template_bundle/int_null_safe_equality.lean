import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def int_null_safe_equalityBuiltin : Expr (Int × Int) Bool :=
  Expr.eq (Expr.fst : Expr (Int × Int) Int)
    (Expr.snd : Expr (Int × Int) Int)

noncomputable def int_null_safe_equalityUdf : Expr (Int × Int) Bool :=
  Expr.udf "int_null_safe_equality" fun p : Int × Int =>
    some (p.1 == p.2)

theorem int_null_safe_equality_funcEq :
    ∀ x, runExpr int_null_safe_equalityUdf x =
      runExpr int_null_safe_equalityBuiltin x := by
  intro x
  cases x with
  | mk _ _ => rfl

noncomputable def int_null_safe_equality : UdfPair2 Int Int Bool where
  builtin := int_null_safe_equalityBuiltin
  udf := int_null_safe_equalityUdf
  funcEq := int_null_safe_equality_funcEq

theorem int_null_safe_equality_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput : Type}
    {τ : Type} (target_name in_name1 in_name2 : ColName)
    [finder : FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt FindCol.proof Bool)).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_null_safe_equalityBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnUpdate target_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_null_safe_equalityUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_null_safe_equality.rewriteWithColumnUpdate target_name in_name1
    in_name2 pre post input

theorem int_null_safe_equality_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_null_safe_equalityBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.filter
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_null_safe_equalityUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_null_safe_equality.rewriteFilter in_name1 in_name2 pre post input

theorem int_null_safe_equality_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
      PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_null_safe_equalityBuiltin))
          Pipeline.nil +++
        post)
      input =
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.withColumnAdd out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              int_null_safe_equalityUdf))
          Pipeline.nil +++
        post)
      input := by
  exact int_null_safe_equality.rewriteWithColumnAdd in_name1 in_name2
    out_name pre post input

theorem int_null_safe_equality_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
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
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                int_null_safe_equalityBuiltin)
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
                int_null_safe_equalityUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_null_safe_equality.rewriteSelect in_name1 in_name2 out_name
    pre post input

theorem int_null_safe_equality_rewriteOrderBy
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
                int_null_safe_equalityBuiltin)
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
                int_null_safe_equalityUdf)
              ascending])
          Pipeline.nil +++
        post)
      input := by
  exact int_null_safe_equality.rewriteOrderBy in_name1 in_name2 ascending
    pre post input

theorem int_null_safe_equality_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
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
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                int_null_safe_equalityBuiltin)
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
                int_null_safe_equalityUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_null_safe_equality.rewriteGroupBy in_name1 in_name2 out_name
    pre post input

theorem int_null_safe_equality_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 Int]
    [FindCol RowSchema in_name2 Int]
    [DecidableEq (Row [{ name := key_name, type := Bool }])]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
      (pre +++
        Pipeline.consOp
          (DFOp.dropDuplicates
            (Expr.consRow key_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                int_null_safe_equalityBuiltin)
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
                int_null_safe_equalityUdf)
              Expr.nilRow))
          Pipeline.nil +++
        post)
      input := by
  exact int_null_safe_equality.rewriteDropDuplicates in_name1 in_name2
    key_name pre post input
