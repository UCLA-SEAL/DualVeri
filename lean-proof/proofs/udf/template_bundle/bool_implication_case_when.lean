import LeanDBProof.PropertySkeleton.Bundle.UDF

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def bool_implication_case_whenBuiltin :
    Expr (Bool × Bool) Bool :=
  Expr.when Expr.fst Expr.snd (Expr.lit true)

noncomputable def bool_implication_case_whenUdf :
    Expr (Bool × Bool) Bool :=
  Expr.udf "bool_implication_case_when" (fun x : Bool × Bool =>
    if x.1 then some x.2 else some true)

theorem bool_implication_case_when_funcEq : ∀ x,
    runExpr bool_implication_case_whenUdf x =
      runExpr bool_implication_case_whenBuiltin x := by
  intro x
  cases x with
  | mk a b =>
    cases a <;> cases b <;> rfl

noncomputable def bool_implication_case_when : UdfPair2 Bool Bool Bool where
  builtin := bool_implication_case_whenBuiltin
  udf := bool_implication_case_whenUdf
  funcEq := bool_implication_case_when_funcEq

theorem bool_implication_case_when_rewriteWithColumnUpdate
    {RowSchema : Schema} {PreInput PostOutput τ : Type}
    (target_name in_name1 in_name2 : ColName)
    [FindCol RowSchema target_name τ]
    [FindCol RowSchema in_name1 Bool]
    [FindCol RowSchema in_name2 Bool]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt
        (FindCol.proof (RowSchema := RowSchema) (name := target_name)
          (ColType := τ)) Bool)).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate target_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                bool_implication_case_when.builtin))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnUpdate target_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                bool_implication_case_when.udf))
            Pipeline.nil +++ post)
        input :=
  bool_implication_case_when.rewriteWithColumnUpdate target_name in_name1
    in_name2 pre post input

theorem bool_implication_case_when_rewriteFilter
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 Bool]
    [FindCol RowSchema in_name2 Bool]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.filter
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                bool_implication_case_when.builtin))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.filter
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                bool_implication_case_when.udf))
            Pipeline.nil +++ post)
        input :=
  bool_implication_case_when.rewriteFilter in_name1 in_name2 pre post input

theorem bool_implication_case_when_rewriteWithColumnAdd
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Bool]
    [FindCol RowSchema in_name2 Bool]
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
                bool_implication_case_when.builtin))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.withColumnAdd out_name
              (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                bool_implication_case_when.udf))
            Pipeline.nil +++ post)
        input :=
  bool_implication_case_when.rewriteWithColumnAdd in_name1 in_name2
    out_name pre post input

theorem bool_implication_case_when_rewriteSelect
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Bool]
    [FindCol RowSchema in_name2 Bool]
    (pre : Pipeline PreInput (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := out_name, type := Bool }]).toType PostOutput)
    (input : PreInput) :
    runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                  bool_implication_case_when.builtin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.select
              (Expr.consRow out_name
                (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                  bool_implication_case_when.udf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input :=
  bool_implication_case_when.rewriteSelect in_name1 in_name2 out_name
    pre post input

theorem bool_implication_case_when_rewriteOrderBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 : ColName)
    [FindCol RowSchema in_name1 Bool]
    [FindCol RowSchema in_name2 Bool]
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
                  bool_implication_case_when.builtin)
                ascending])
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.orderBy
              [SortKey.byExpr
                (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                  bool_implication_case_when.udf)
                ascending])
            Pipeline.nil +++ post)
        input :=
  bool_implication_case_when.rewriteOrderBy in_name1 in_name2 ascending
    pre post input

theorem bool_implication_case_when_rewriteGroupBy
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 out_name : ColName)
    [FindCol RowSchema in_name1 Bool]
    [FindCol RowSchema in_name2 Bool]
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
                  bool_implication_case_when.builtin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.groupBy
              (Expr.consRow out_name
                (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                  bool_implication_case_when.udf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input :=
  bool_implication_case_when.rewriteGroupBy in_name1 in_name2 out_name
    pre post input

theorem bool_implication_case_when_rewriteDropDuplicates
    {RowSchema : Schema} {PreInput PostOutput : Type}
    (in_name1 in_name2 key_name : ColName)
    [FindCol RowSchema in_name1 Bool]
    [FindCol RowSchema in_name2 Bool]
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
                  bool_implication_case_when.builtin)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input =
      runPipeline
        (pre +++
          Pipeline.consOp
            (DFOp.dropDuplicates
              (Expr.consRow key_name
                (((Expr.byName in_name1).pair (Expr.byName in_name2)).compose
                  bool_implication_case_when.udf)
                Expr.nilRow))
            Pipeline.nil +++ post)
        input :=
  bool_implication_case_when.rewriteDropDuplicates in_name1 in_name2
    key_name pre post input
