import LeanDBProof.Lemma

namespace LeanDBProof

noncomputable def size_zero_null_aware_partition_vs_sizeLhs :
    Expr (List (Option Int)) Nat :=
  Expr.add
    (Expr.compose
      (Expr.filter
        (Expr.id : Expr (List (Option Int)) (List (Option Int)))
        (Expr.eq (Expr.id : Expr (Option Int) (Option Int))
          (Expr.lit (some (0 : Int)) : Expr (Option Int) (Option Int))))
      (Expr.size : Expr (List (Option Int)) Nat))
    (Expr.compose
      (Expr.filter
        (Expr.id : Expr (List (Option Int)) (List (Option Int)))
        (Expr.or
          (Expr.isNull : Expr (Option Int) Bool)
          (Expr.ne (Expr.id : Expr (Option Int) (Option Int))
            (Expr.lit (some (0 : Int)) : Expr (Option Int) (Option Int)))))
      (Expr.size : Expr (List (Option Int)) Nat))

noncomputable def size_zero_null_aware_partition_vs_sizeRhs :
    Expr (List (Option Int)) Nat :=
  (Expr.size : Expr (List (Option Int)) Nat)

private theorem size_zero_null_aware_partition_vs_size_len
    (xs : List (Option Int)) :
    (List.filter (fun x => x == some (0 : Int)) xs).length +
      (List.filter (fun x => x.isNone || !(x == some (0 : Int))) xs).length =
        xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases x with
      | none =>
          simp
          omega
      | some n =>
          by_cases h : n = 0
          · subst h
            simp
            omega
          · have hb : (n == (0 : Int)) = false := by
              simp [BEq.beq, h]
            simp [hb]
            omega

theorem size_zero_null_aware_partition_vs_size_funcEq :
    size_zero_null_aware_partition_vs_sizeLhs ≃
      size_zero_null_aware_partition_vs_sizeRhs := by
  intro xs
  simp [size_zero_null_aware_partition_vs_sizeLhs,
    size_zero_null_aware_partition_vs_sizeRhs, runExpr,
    size_zero_null_aware_partition_vs_size_len]

noncomputable def size_zero_null_aware_partition_vs_sizeRowLhs
    {RowSchema : Schema} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) Nat :=
  Expr.compose
    (Expr.byName (RowSchema := RowSchema) arrName
      (ColType := List (Option Int)))
    size_zero_null_aware_partition_vs_sizeLhs

noncomputable def size_zero_null_aware_partition_vs_sizeRowRhs
    {RowSchema : Schema} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) Nat :=
  Expr.compose
    (Expr.byName (RowSchema := RowSchema) arrName
      (ColType := List (Option Int)))
    size_zero_null_aware_partition_vs_sizeRhs

private theorem size_zero_null_aware_partition_vs_size_rowFuncEq
    {RowSchema : Schema} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    size_zero_null_aware_partition_vs_sizeRowLhs
        (RowSchema := RowSchema) arrName ≃
      size_zero_null_aware_partition_vs_sizeRowRhs
        (RowSchema := RowSchema) arrName := by
  intro row
  simp [size_zero_null_aware_partition_vs_sizeRowLhs,
    size_zero_null_aware_partition_vs_sizeRowRhs, runExpr]
  cases h : runExpr (Expr.byName (RowSchema := RowSchema) arrName
      (ColType := List (Option Int))) row with
  | none => simp [h]
  | some xs =>
      simp [h, size_zero_null_aware_partition_vs_size_funcEq xs]

noncomputable def size_zero_null_aware_partition_vs_sizeSelectLhs
    {RowSchema : Schema} (arrName outName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName
    (size_zero_null_aware_partition_vs_sizeRowLhs
      (RowSchema := RowSchema) arrName)
    Expr.nilRow

noncomputable def size_zero_null_aware_partition_vs_sizeSelectRhs
    {RowSchema : Schema} (arrName outName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName
    (size_zero_null_aware_partition_vs_sizeRowRhs
      (RowSchema := RowSchema) arrName)
    Expr.nilRow

private theorem size_zero_null_aware_partition_vs_size_selectFuncEq
    {RowSchema : Schema} (arrName outName : ColName)
    [FindCol RowSchema arrName (List (Option Int))] :
    size_zero_null_aware_partition_vs_sizeSelectLhs
        (RowSchema := RowSchema) arrName outName ≃
      size_zero_null_aware_partition_vs_sizeSelectRhs
        (RowSchema := RowSchema) arrName outName := by
  intro row
  simp [size_zero_null_aware_partition_vs_sizeSelectLhs,
    size_zero_null_aware_partition_vs_sizeSelectRhs, runExpr]
  rw [size_zero_null_aware_partition_vs_size_rowFuncEq arrName row]

theorem size_zero_null_aware_partition_vs_size_withColumnUpdate
    {RowSchema : Schema} {targetName : ColName} {Old : Type}
    [FindCol RowSchema targetName Old]
    (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat
        (Schema.replaceAt
          (FindCol.proof (name := targetName) (ColType := Old)) Nat)).toType
      Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate (RowSchema := RowSchema) targetName
          (α := Old) (β := Nat)
          (size_zero_null_aware_partition_vs_sizeRowLhs arrName))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate (RowSchema := RowSchema) targetName
          (α := Old) (β := Nat)
          (size_zero_null_aware_partition_vs_sizeRowRhs arrName))
        post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext targetName
      (size_zero_null_aware_partition_vs_size_rowFuncEq arrName))
    post (runPipeline pre input)

theorem size_zero_null_aware_partition_vs_size_withColumnAdd
    {RowSchema : Schema} (arrName newName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat (RowSchema ⊕ [{ name := newName, type := Nat }])).toType
      Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd (RowSchema := RowSchema) newName
          (size_zero_null_aware_partition_vs_sizeRowLhs arrName))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd (RowSchema := RowSchema) newName
          (size_zero_null_aware_partition_vs_sizeRowRhs arrName))
        post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext newName
      (size_zero_null_aware_partition_vs_size_rowFuncEq arrName))
    post (runPipeline pre input)

theorem size_zero_null_aware_partition_vs_size_select
    {RowSchema : Schema} (arrName outName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.flat [{ name := outName, type := Nat }]).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (size_zero_null_aware_partition_vs_sizeSelectLhs arrName outName))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (size_zero_null_aware_partition_vs_sizeSelectRhs arrName outName))
        post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (size_zero_null_aware_partition_vs_size_selectFuncEq arrName outName))
    post (runPipeline pre input)

theorem size_zero_null_aware_partition_vs_size_orderBy
    {RowSchema : Schema} (arrName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    (ascending : Bool)
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_zero_null_aware_partition_vs_sizeRowLhs arrName)
            ascending])
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_zero_null_aware_partition_vs_sizeRowRhs arrName)
            ascending])
        post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  apply consOp_equiv_of_DFOp_equiv _ post (runPipeline pre input)
  apply DFOp_orderBy_equiv_of_funext
  intro r1 r2
  have h1 := size_zero_null_aware_partition_vs_size_rowFuncEq arrName r1
  have h2 := size_zero_null_aware_partition_vs_size_rowFuncEq arrName r2
  simp [SortKey.lexCompare, SortKey.byExpr]
  rw [h1, h2]

theorem size_zero_null_aware_partition_vs_size_groupBy
    {RowSchema : Schema} (arrName outName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    [DecidableEq (Row [{ name := outName, type := Nat }])]
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline
      (DataKind.grouped [{ name := outName, type := Nat }] RowSchema).toType
      Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_zero_null_aware_partition_vs_sizeSelectLhs arrName outName))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_zero_null_aware_partition_vs_sizeSelectRhs arrName outName))
        post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (size_zero_null_aware_partition_vs_size_selectFuncEq arrName outName))
    post (runPipeline pre input)

theorem size_zero_null_aware_partition_vs_size_dropDuplicates
    {RowSchema : Schema} (arrName outName : ColName)
    [FindCol RowSchema arrName (List (Option Int))]
    [DecidableEq (Row [{ name := outName, type := Nat }])]
    {In Out : Type}
    (pre : Pipeline In (DataKind.flat RowSchema).toType)
    (post : Pipeline (DataKind.flat RowSchema).toType Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_zero_null_aware_partition_vs_sizeSelectLhs arrName outName))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_zero_null_aware_partition_vs_sizeSelectRhs arrName outName))
        post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (size_zero_null_aware_partition_vs_size_selectFuncEq arrName outName))
    post (runPipeline pre input)

end LeanDBProof
