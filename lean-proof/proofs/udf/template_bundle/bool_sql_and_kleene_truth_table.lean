import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def bool_sql_and_kleene_truth_tableBuiltin :
    Expr (Option Bool × Option Bool) Bool :=
  let a : Expr (Option Bool × Option Bool) (Option Bool) := Expr.fst
  let b : Expr (Option Bool × Option Bool) (Option Bool) := Expr.snd
  let aFalse : Expr (Option Bool × Option Bool) Bool :=
    Expr.eq a (Expr.lit (some false))
  let bFalse : Expr (Option Bool × Option Bool) Bool :=
    Expr.eq b (Expr.lit (some false))
  let aNull : Expr (Option Bool × Option Bool) Bool :=
    a.compose Expr.isNull
  let bNull : Expr (Option Bool × Option Bool) Bool :=
    b.compose Expr.isNull
  Expr.when (Expr.or aFalse bFalse) (Expr.lit false)
    (Expr.when (Expr.or aNull bNull) Expr.null (Expr.lit true))

noncomputable def bool_sql_and_kleene_truth_tableUdf :
    Expr (Option Bool × Option Bool) Bool :=
  Expr.udf "bool_sql_and_kleene_truth_table" fun p =>
    match p.2 with
    | some false => some false
    | _ =>
      match p.1 with
      | none => none
      | some false => some false
      | some true =>
        match p.2 with
        | none => none
        | some _ => some true

theorem bool_sql_and_kleene_truth_table_funcEq :
    ∀ x, runExpr bool_sql_and_kleene_truth_tableUdf x =
      runExpr bool_sql_and_kleene_truth_tableBuiltin x := by
  rintro ⟨a, b⟩
  cases a with
  | none =>
    cases b with
    | none => simp [runExpr, bool_sql_and_kleene_truth_tableUdf,
        bool_sql_and_kleene_truth_tableBuiltin]
    | some bv =>
      cases bv <;> simp [runExpr, bool_sql_and_kleene_truth_tableUdf,
        bool_sql_and_kleene_truth_tableBuiltin]
  | some av =>
    cases av <;> cases b with
    | none => simp [runExpr, bool_sql_and_kleene_truth_tableUdf,
        bool_sql_and_kleene_truth_tableBuiltin]
    | some bv =>
      cases bv <;> simp [runExpr, bool_sql_and_kleene_truth_tableUdf,
        bool_sql_and_kleene_truth_tableBuiltin]

noncomputable def bool_sql_and_kleene_truth_table :
    UdfPair2 (Option Bool) (Option Bool) Bool where
  builtin := bool_sql_and_kleene_truth_tableBuiltin
  udf := bool_sql_and_kleene_truth_tableUdf
  funcEq := bool_sql_and_kleene_truth_table_funcEq

theorem bool_sql_and_kleene_truth_table_rewriteWithColumnUpdate :
    ∀ {τ : Type} {RowSchema : Schema} {PreInput PostOutput : Type}
      (target_name in_name1 in_name2 : ColName)
      [finder : FindCol RowSchema target_name τ]
      [FindCol RowSchema in_name1 (Option Bool)]
      [FindCol RowSchema in_name2 (Option Bool)]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.flat
          (Schema.replaceAt (FindCol.proof (self := finder)) Bool)).toType
        PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate target_name (((Expr.byName in_name1).pair
            (Expr.byName in_name2)).compose
            bool_sql_and_kleene_truth_table.builtin)) Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnUpdate target_name (((Expr.byName in_name1).pair
            (Expr.byName in_name2)).compose
            bool_sql_and_kleene_truth_table.udf)) Pipeline.nil +++ post)
        input := by
  intro τ RowSchema PreInput PostOutput target_name in_name1 in_name2
  intro finder _ _ pre post input
  exact bool_sql_and_kleene_truth_table.rewriteWithColumnUpdate
    target_name in_name1 in_name2 pre post input

theorem bool_sql_and_kleene_truth_table_rewriteFilter :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name1 in_name2 : ColName)
      [FindCol RowSchema in_name1 (Option Bool)]
      [FindCol RowSchema in_name2 (Option Bool)]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter (((Expr.byName in_name1).pair
            (Expr.byName in_name2)).compose
            bool_sql_and_kleene_truth_table.builtin)) Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.filter (((Expr.byName in_name1).pair
            (Expr.byName in_name2)).compose
            bool_sql_and_kleene_truth_table.udf)) Pipeline.nil +++ post)
        input := by
  intro RowSchema PreInput PostOutput in_name1 in_name2 _ _ pre post input
  exact bool_sql_and_kleene_truth_table.rewriteFilter in_name1 in_name2
    pre post input

theorem bool_sql_and_kleene_truth_table_rewriteWithColumnAdd :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name1 in_name2 out_name : ColName)
      [FindCol RowSchema in_name1 (Option Bool)]
      [FindCol RowSchema in_name2 (Option Bool)]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.flat (RowSchema ⊕ [{ name := out_name, type := Bool }])).toType
        PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd out_name (((Expr.byName in_name1).pair
            (Expr.byName in_name2)).compose
            bool_sql_and_kleene_truth_table.builtin)) Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnAdd out_name (((Expr.byName in_name1).pair
            (Expr.byName in_name2)).compose
            bool_sql_and_kleene_truth_table.udf)) Pipeline.nil +++ post)
        input := by
  intro RowSchema PreInput PostOutput in_name1 in_name2 out_name
  intro _ _ pre post input
  exact bool_sql_and_kleene_truth_table.rewriteWithColumnAdd
    in_name1 in_name2 out_name pre post input

theorem bool_sql_and_kleene_truth_table_rewriteSelect :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name1 in_name2 out_name : ColName)
      [FindCol RowSchema in_name1 (Option Bool)]
      [FindCol RowSchema in_name2 (Option Bool)]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.flat [{ name := out_name, type := Bool }]).toType PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.builtin) Expr.nilRow))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.select (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.udf) Expr.nilRow))
          Pipeline.nil +++ post) input := by
  intro RowSchema PreInput PostOutput in_name1 in_name2 out_name
  intro _ _ pre post input
  exact bool_sql_and_kleene_truth_table.rewriteSelect
    in_name1 in_name2 out_name pre post input

theorem bool_sql_and_kleene_truth_table_rewriteOrderBy :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name1 in_name2 : ColName)
      [FindCol RowSchema in_name1 (Option Bool)]
      [FindCol RowSchema in_name2 (Option Bool)] [Ord Bool]
      (ascending : Bool)
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.builtin) ascending])
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.orderBy [SortKey.byExpr
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.udf) ascending])
          Pipeline.nil +++ post) input := by
  intro RowSchema PreInput PostOutput in_name1 in_name2 _ _ _ ascending
  intro pre post input
  exact bool_sql_and_kleene_truth_table.rewriteOrderBy
    in_name1 in_name2 ascending pre post input

theorem bool_sql_and_kleene_truth_table_rewriteGroupBy :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name1 in_name2 out_name : ColName)
      [FindCol RowSchema in_name1 (Option Bool)]
      [FindCol RowSchema in_name2 (Option Bool)]
      [DecidableEq (Row [{ name := out_name, type := Bool }])]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline
        (DataKind.grouped [{ name := out_name, type := Bool }] RowSchema).toType
        PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.builtin) Expr.nilRow))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.groupBy (Expr.consRow out_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.udf) Expr.nilRow))
          Pipeline.nil +++ post) input := by
  intro RowSchema PreInput PostOutput in_name1 in_name2 out_name
  intro _ _ _ pre post input
  exact bool_sql_and_kleene_truth_table.rewriteGroupBy
    in_name1 in_name2 out_name pre post input

theorem bool_sql_and_kleene_truth_table_rewriteDropDuplicates :
    ∀ {RowSchema : Schema} {PreInput PostOutput : Type}
      (in_name1 in_name2 key_name : ColName)
      [FindCol RowSchema in_name1 (Option Bool)]
      [FindCol RowSchema in_name2 (Option Bool)]
      [DecidableEq (Row [{ name := key_name, type := Bool }])]
      (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
      (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
      (input : PreInput),
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.builtin) Expr.nilRow))
          Pipeline.nil +++ post) input =
      runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.dropDuplicates (Expr.consRow key_name
            (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
              bool_sql_and_kleene_truth_table.udf) Expr.nilRow))
          Pipeline.nil +++ post) input := by
  intro RowSchema PreInput PostOutput in_name1 in_name2 key_name
  intro _ _ _ pre post input
  exact bool_sql_and_kleene_truth_table.rewriteDropDuplicates
    in_name1 in_name2 key_name pre post input
