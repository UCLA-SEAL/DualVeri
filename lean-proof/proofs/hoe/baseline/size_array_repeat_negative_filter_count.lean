import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def size_array_repeat_negative_filter_countLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.arrayRepeat (Expr.lit (0 : Int))
      (Expr.compose
        (Expr.filter Expr.id
          (Expr.lt Expr.id (Expr.lit (some (0 : Int)))))
        (Expr.compose Expr.size Expr.cast)))
    Expr.size

noncomputable def size_array_repeat_negative_filter_countRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter Expr.id
      (Expr.lt Expr.id (Expr.lit (some (0 : Int)))))
    Expr.size

theorem size_array_repeat_negative_filter_countFuncEq :
    size_array_repeat_negative_filter_countLhs ≃
      size_array_repeat_negative_filter_countRhs := by
  intro xs
  simp [size_array_repeat_negative_filter_countLhs,
    size_array_repeat_negative_filter_countRhs, runExpr, Castable.cast]

noncomputable def size_array_repeat_negative_filter_countLhsOnCol
    {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef) size_array_repeat_negative_filter_countLhs

noncomputable def size_array_repeat_negative_filter_countRhsOnCol
    {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef) size_array_repeat_negative_filter_countRhs

theorem size_array_repeat_negative_filter_countOnColEq
    {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    size_array_repeat_negative_filter_countLhsOnCol arrRef ≃
      size_array_repeat_negative_filter_countRhsOnCol arrRef := by
  intro r
  unfold size_array_repeat_negative_filter_countLhsOnCol
    size_array_repeat_negative_filter_countRhsOnCol
  simp only [runExpr]
  cases Row.getCol arrRef r with
  | none => simp
  | some xs => simp [size_array_repeat_negative_filter_countFuncEq xs]

noncomputable def size_array_repeat_negative_filter_countLhsRow
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) (Row [⟨keyName, Nat⟩]) :=
  Expr.consRow keyName
    (size_array_repeat_negative_filter_countLhsOnCol arrRef) Expr.nilRow

noncomputable def size_array_repeat_negative_filter_countRhsRow
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) (Row [⟨keyName, Nat⟩]) :=
  Expr.consRow keyName
    (size_array_repeat_negative_filter_countRhsOnCol arrRef) Expr.nilRow

theorem size_array_repeat_negative_filter_countRowEq
    {RowSchema : Schema} {arrName : ColName} (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    size_array_repeat_negative_filter_countLhsRow keyName arrRef ≃
      size_array_repeat_negative_filter_countRhsRow keyName arrRef := by
  intro r
  simp [size_array_repeat_negative_filter_countLhsRow,
    size_array_repeat_negative_filter_countRhsRow, runExpr,
    size_array_repeat_negative_filter_countOnColEq arrRef r]

theorem size_array_repeat_negative_filter_countSwapOfDFOpEquiv
    {In Out : Type} {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind} (opEq : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (x : In) :
    runPipeline
      (pre +++ (Pipeline.consOp op Pipeline.nil +++ post)) x =
    runPipeline
      (pre +++ (Pipeline.consOp opAlt Pipeline.nil +++ post)) x := by
  rw [runPipeline_append]
  rw [runPipeline_append]
  rw [runPipeline_append]
  rw [runPipeline_append]
  simp only [runPipeline]
  unfold DFOp.equiv at opEq
  exact congrArg (runPipeline post) (opEq (runPipeline pre x))

theorem size_array_repeat_negative_filter_count_withColumnUpdate
    {In Out γ : Type} {RowSchema : Schema} {arrName updateName : ColName}
    [finder : FindCol RowSchema updateName γ]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof Nat)) Out)
    (x : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnUpdate updateName
          (size_array_repeat_negative_filter_countLhsOnCol arrRef))
        Pipeline.nil +++ post)) x =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnUpdate updateName
          (size_array_repeat_negative_filter_countRhsOnCol arrRef))
        Pipeline.nil +++ post)) x := by
  exact size_array_repeat_negative_filter_countSwapOfDFOpEquiv
    (DFOp_withColumnUpdate_equiv_of_funext updateName
      (size_array_repeat_negative_filter_countOnColEq arrRef)) pre post x

theorem size_array_repeat_negative_filter_count_withColumnAdd
    {In Out : Type} {RowSchema : Schema} {arrName newName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (RowSchema ⊕ [⟨newName, Nat⟩])) Out)
    (x : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnAdd newName
          (size_array_repeat_negative_filter_countLhsOnCol arrRef))
        Pipeline.nil +++ post)) x =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.withColumnAdd newName
          (size_array_repeat_negative_filter_countRhsOnCol arrRef))
        Pipeline.nil +++ post)) x := by
  exact size_array_repeat_negative_filter_countSwapOfDFOpEquiv
    (DFOp_withColumnAdd_equiv_of_funext newName
      (size_array_repeat_negative_filter_countOnColEq arrRef)) pre post x

theorem size_array_repeat_negative_filter_count_select
    {In Out : Type} {RowSchema : Schema} {arrName keyName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [⟨keyName, Nat⟩]) Out) (x : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.select
          (size_array_repeat_negative_filter_countLhsRow keyName arrRef))
        Pipeline.nil +++ post)) x =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.select
          (size_array_repeat_negative_filter_countRhsRow keyName arrRef))
        Pipeline.nil +++ post)) x := by
  exact size_array_repeat_negative_filter_countSwapOfDFOpEquiv
    (DFOp_select_equiv_of_funext
      (size_array_repeat_negative_filter_countRowEq keyName arrRef)) pre post x

theorem size_array_repeat_negative_filter_count_orderBy
    {In Out : Type} {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (x : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_array_repeat_negative_filter_countLhsOnCol arrRef) true])
        Pipeline.nil +++ post)) x =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_array_repeat_negative_filter_countRhsOnCol arrRef) true])
        Pipeline.nil +++ post)) x := by
  exact size_array_repeat_negative_filter_countSwapOfDFOpEquiv
    (DFOp_orderBy_equiv_of_funext (by
      intro r1 r2
      simp [SortKey.lexCompare, SortKey.byExpr,
        size_array_repeat_negative_filter_countOnColEq arrRef r1,
        size_array_repeat_negative_filter_countOnColEq arrRef r2])) pre post x

theorem size_array_repeat_negative_filter_count_groupBy
    {In Out : Type} {RowSchema : Schema} {arrName keyName : ColName}
    [DecidableEq (Row [⟨keyName, Nat⟩])]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (GroupedDatabase [⟨keyName, Nat⟩] RowSchema) Out)
    (x : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.groupBy
          (size_array_repeat_negative_filter_countLhsRow keyName arrRef))
        Pipeline.nil +++ post)) x =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.groupBy
          (size_array_repeat_negative_filter_countRhsRow keyName arrRef))
        Pipeline.nil +++ post)) x := by
  exact size_array_repeat_negative_filter_countSwapOfDFOpEquiv
    (DFOp_groupBy_equiv_of_funext
      (size_array_repeat_negative_filter_countRowEq keyName arrRef)) pre post x

theorem size_array_repeat_negative_filter_count_dropDuplicates
    {In Out : Type} {RowSchema : Schema} {arrName keyName : ColName}
    [DecidableEq (Row [⟨keyName, Nat⟩])]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out) (x : In) :
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.dropDuplicates
          (size_array_repeat_negative_filter_countLhsRow keyName arrRef))
        Pipeline.nil +++ post)) x =
    runPipeline
      (pre +++ (Pipeline.consOp
        (DFOp.dropDuplicates
          (size_array_repeat_negative_filter_countRhsRow keyName arrRef))
        Pipeline.nil +++ post)) x := by
  exact size_array_repeat_negative_filter_countSwapOfDFOpEquiv
    (DFOp_dropDuplicates_equiv_of_funext
      (size_array_repeat_negative_filter_countRowEq keyName arrRef)) pre post x
