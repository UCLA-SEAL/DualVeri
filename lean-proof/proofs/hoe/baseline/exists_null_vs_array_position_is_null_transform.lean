import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def exists_null_vs_array_position_is_null_transformLhs :
    Expr (List (Option Int)) Bool :=
  Expr.exists Expr.id Expr.isNull

noncomputable def exists_null_vs_array_position_is_null_transformRhs :
    Expr (List (Option Int)) Bool :=
  Expr.gt
    (Expr.arrayPosition
      (Expr.transform
        (Expr.id : Expr (List (Option Int)) (List (Option Int)))
        Expr.isNull)
      (Expr.lit (some true) : Expr (List (Option Int)) (Option Bool)))
    (Expr.lit none : Expr (List (Option Int)) (Option Nat))

private theorem any_isNone_eq_idx : ∀ xs : List (Option Int),
    xs.any (fun x => x.isNone) =
      (compare
        (@List.idxOf? (Option Bool) instBEqOfDecidableEq (some true)
          (List.map (fun x => some x.isNone) xs))
        none == Ordering.gt) := by
  intro xs
  induction xs with
  | nil => simp [List.idxOf?_nil]
  | cons x xs ih =>
      cases x with
      | none => simp [List.idxOf?_cons]; rfl
      | some a =>
          simp only [List.any_cons, Option.isNone_some, Bool.false_or,
            List.map_cons, ih]
          simp only [List.idxOf?_cons]
          cases @List.idxOf? (Option Bool) instBEqOfDecidableEq (some true)
              (List.map (fun x => some x.isNone) xs) with
          | none => simp
          | some n => simp only [Option.map_some]; rfl

theorem exists_null_vs_array_position_is_null_transformFuncEq :
    exists_null_vs_array_position_is_null_transformLhs ≃
      exists_null_vs_array_position_is_null_transformRhs := by
  intro xs
  simp [exists_null_vs_array_position_is_null_transformLhs,
    exists_null_vs_array_position_is_null_transformRhs, runExpr]
  exact any_isNone_eq_idx xs

noncomputable def exists_null_vs_array_position_is_null_transformRowLhs
    {RowSchema : Schema} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) Bool :=
  Expr.compose (Expr.byName (RowSchema := RowSchema) arrName)
    exists_null_vs_array_position_is_null_transformLhs

noncomputable def exists_null_vs_array_position_is_null_transformRowRhs
    {RowSchema : Schema} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) Bool :=
  Expr.compose (Expr.byName (RowSchema := RowSchema) arrName)
    exists_null_vs_array_position_is_null_transformRhs

theorem exists_null_vs_array_position_is_null_transformRowFuncEq
    {RowSchema : Schema} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    exists_null_vs_array_position_is_null_transformRowLhs
        (RowSchema := RowSchema) arrName ≃
      exists_null_vs_array_position_is_null_transformRowRhs
        (RowSchema := RowSchema) arrName := by
  intro row
  simp [exists_null_vs_array_position_is_null_transformRowLhs,
    exists_null_vs_array_position_is_null_transformRowRhs, runExpr]
  cases runExpr (Expr.byName (RowSchema := RowSchema) arrName) row with
  | none => rfl
  | some xs => exact exists_null_vs_array_position_is_null_transformFuncEq xs

noncomputable def exists_null_vs_array_position_is_null_transformKeyLhs
    {RowSchema : Schema} (arrName keyName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) (Row [{ name := keyName, type := Bool }]) :=
  Expr.consRow keyName
    (exists_null_vs_array_position_is_null_transformRowLhs
      (RowSchema := RowSchema) arrName)
    Expr.nilRow

noncomputable def exists_null_vs_array_position_is_null_transformKeyRhs
    {RowSchema : Schema} (arrName keyName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) (Row [{ name := keyName, type := Bool }]) :=
  Expr.consRow keyName
    (exists_null_vs_array_position_is_null_transformRowRhs
      (RowSchema := RowSchema) arrName)
    Expr.nilRow

theorem exists_null_vs_array_position_is_null_transformKeyFuncEq
    {RowSchema : Schema} (arrName keyName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    exists_null_vs_array_position_is_null_transformKeyLhs
        (RowSchema := RowSchema) arrName keyName ≃
      exists_null_vs_array_position_is_null_transformKeyRhs
        (RowSchema := RowSchema) arrName keyName := by
  intro row
  simp [exists_null_vs_array_position_is_null_transformKeyLhs,
    exists_null_vs_array_position_is_null_transformKeyRhs, runExpr]
  exact congrArg (fun x => (x, ()))
    (exists_null_vs_array_position_is_null_transformRowFuncEq
      (RowSchema := RowSchema) arrName row)

private theorem op_context_eq {InputKind OutputKind : DataKind} {In Out : Type}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ (Pipeline.consOp op Pipeline.nil) +++ post) input =
      runPipeline (pre +++ (Pipeline.consOp opAlt Pipeline.nil) +++ post)
        input := by
  repeat rw [runPipeline_append]
  exact congrArg (runPipeline post) (h (runPipeline pre input))

theorem exists_null_vs_array_position_is_null_transform_withColumnUpdate
    {RowSchema : Schema} {In Out OldType : Type}
    (arrName updateName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    [FindCol RowSchema updateName OldType]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (Schema.replaceAt (FindCol.proof
        (RowSchema := RowSchema) (name := updateName)
        (ColType := OldType)) Bool)).toType Out)
    (input : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnUpdate updateName
          (exists_null_vs_array_position_is_null_transformRowLhs arrName))
        Pipeline.nil) +++ post) input =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnUpdate updateName
          (exists_null_vs_array_position_is_null_transformRowRhs arrName))
        Pipeline.nil) +++ post) input := by
  apply op_context_eq
  apply DFOp_withColumnUpdate_equiv_of_funext
  exact exists_null_vs_array_position_is_null_transformRowFuncEq arrName

theorem exists_null_vs_array_position_is_null_transform_filter
    {RowSchema : Schema} {In Out : Type} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.filter
          (exists_null_vs_array_position_is_null_transformRowLhs arrName))
        Pipeline.nil) +++ post) input =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.filter
          (exists_null_vs_array_position_is_null_transformRowRhs arrName))
        Pipeline.nil) +++ post) input := by
  apply op_context_eq
  apply DFOp_filter_equiv_of_funext
  exact exists_null_vs_array_position_is_null_transformRowFuncEq arrName

theorem exists_null_vs_array_position_is_null_transform_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (arrName newName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := newName, type := Bool }])).toType
      Out)
    (input : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnAdd newName
          (exists_null_vs_array_position_is_null_transformRowLhs arrName))
        Pipeline.nil) +++ post) input =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnAdd newName
          (exists_null_vs_array_position_is_null_transformRowRhs arrName))
        Pipeline.nil) +++ post) input := by
  apply op_context_eq
  apply DFOp_withColumnAdd_equiv_of_funext
  exact exists_null_vs_array_position_is_null_transformRowFuncEq arrName

theorem exists_null_vs_array_position_is_null_transform_select
    {RowSchema : Schema} {In Out : Type} (arrName outName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outName, type := Bool }]).toType Out)
    (input : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.select
          (exists_null_vs_array_position_is_null_transformKeyLhs
            arrName outName))
        Pipeline.nil) +++ post) input =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.select
          (exists_null_vs_array_position_is_null_transformKeyRhs
            arrName outName))
        Pipeline.nil) +++ post) input := by
  apply op_context_eq
  apply DFOp_select_equiv_of_funext
  exact exists_null_vs_array_position_is_null_transformKeyFuncEq arrName outName

theorem exists_null_vs_array_position_is_null_transform_orderBy
    {RowSchema : Schema} {In Out : Type} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    (ascending : Bool)
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (exists_null_vs_array_position_is_null_transformRowLhs arrName)
            ascending])
        Pipeline.nil) +++ post) input =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (exists_null_vs_array_position_is_null_transformRowRhs arrName)
            ascending])
        Pipeline.nil) +++ post) input := by
  apply op_context_eq
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  have h1 := exists_null_vs_array_position_is_null_transformRowFuncEq
    (RowSchema := RowSchema) arrName r1
  have h2 := exists_null_vs_array_position_is_null_transformRowFuncEq
    (RowSchema := RowSchema) arrName r2
  simp [SortKey.lexCompare, SortKey.byExpr, h1, h2]

theorem exists_null_vs_array_position_is_null_transform_groupBy
    {RowSchema : Schema} {In Out : Type} (arrName keyName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    [DecidableEq (Row [{ name := keyName, type := Bool }])]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := keyName, type := Bool }] RowSchema).toType
      Out)
    (input : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.groupBy
          (exists_null_vs_array_position_is_null_transformKeyLhs
            arrName keyName))
        Pipeline.nil) +++ post) input =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.groupBy
          (exists_null_vs_array_position_is_null_transformKeyRhs
            arrName keyName))
        Pipeline.nil) +++ post) input := by
  apply op_context_eq
  apply DFOp_groupBy_equiv_of_funext
  exact exists_null_vs_array_position_is_null_transformKeyFuncEq arrName keyName

theorem exists_null_vs_array_position_is_null_transform_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (arrName keyName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    [DecidableEq (Row [{ name := keyName, type := Bool }])]
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out) (input : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.dropDuplicates
          (exists_null_vs_array_position_is_null_transformKeyLhs
            arrName keyName))
        Pipeline.nil) +++ post) input =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.dropDuplicates
          (exists_null_vs_array_position_is_null_transformKeyRhs
            arrName keyName))
        Pipeline.nil) +++ post) input := by
  apply op_context_eq
  apply DFOp_dropDuplicates_equiv_of_funext
  exact exists_null_vs_array_position_is_null_transformKeyFuncEq arrName keyName
