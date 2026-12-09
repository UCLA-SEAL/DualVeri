import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def size_reverseLhs : Expr (List (Option Int)) Nat :=
  Expr.compose (Expr.compose Expr.id Expr.reverse) Expr.size

noncomputable def size_reverseRhs : Expr (List (Option Int)) Nat :=
  Expr.compose Expr.id Expr.size

theorem size_reverse_funcEq : size_reverseLhs ≃ size_reverseRhs := by
  intro xs
  unfold size_reverseLhs size_reverseRhs
  change some xs.reverse.length = some xs.length
  rw [List.length_reverse]

noncomputable def size_reverseRowLhs {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef) size_reverseLhs

noncomputable def size_reverseRowRhs {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef) size_reverseRhs

theorem size_reverse_rowFuncEq {RowSchema : Schema} {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    size_reverseRowLhs arrRef ≃ size_reverseRowRhs arrRef := by
  intro row
  unfold size_reverseRowLhs size_reverseRowRhs
  dsimp [runExpr]
  cases Row.getCol arrRef row with
  | none => simp
  | some xs => simp [size_reverse_funcEq xs]

noncomputable def size_reverseSelectLhs {RowSchema : Schema} {arrName : ColName}
    (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName (size_reverseRowLhs arrRef) Expr.nilRow

noncomputable def size_reverseSelectRhs {RowSchema : Schema} {arrName : ColName}
    (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName (size_reverseRowRhs arrRef) Expr.nilRow

theorem size_reverse_selectFuncEq {RowSchema : Schema} {arrName : ColName}
    (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    size_reverseSelectLhs outName arrRef ≃
      size_reverseSelectRhs outName arrRef := by
  intro row
  unfold size_reverseSelectLhs size_reverseSelectRhs
  dsimp [runExpr]
  rw [size_reverse_rowFuncEq arrRef row]

theorem size_reverse_withColumnUpdate_pipeline {In Out : Type}
    {RowSchema : Schema} {arrName updateName : ColName} {OldType : Type}
    [finder : FindCol RowSchema updateName OldType]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt finder.proof Nat)) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate updateName (size_reverseRowLhs arrRef)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate updateName (size_reverseRowRhs arrRef)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext updateName
      (size_reverse_rowFuncEq arrRef)) post (runPipeline pre input)

theorem size_reverse_withColumnAdd_pipeline {In Out : Type}
    {RowSchema : Schema} {arrName : ColName}
    (newName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := newName, type := Nat }])) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName (size_reverseRowLhs arrRef)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName (size_reverseRowRhs arrRef)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext newName
      (size_reverse_rowFuncEq arrRef)) post (runPipeline pre input)

theorem size_reverse_select_pipeline {In Out : Type}
    {RowSchema : Schema} {arrName : ColName}
    (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [{ name := outName, type := Nat }]) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (size_reverseSelectLhs outName arrRef)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select (size_reverseSelectRhs outName arrRef)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (size_reverse_selectFuncEq outName arrRef)) post (runPipeline pre input)

theorem size_reverse_orderBy_pipeline {In Out : Type}
    {RowSchema : Schema} {arrName : ColName}
    (ascending : Bool)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr (size_reverseRowLhs arrRef) ascending]) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr (size_reverseRowRhs arrRef) ascending]) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  have opEq :
      (DFOp.orderBy
        [SortKey.byExpr (size_reverseRowLhs arrRef) ascending] :
        DFOp (.flat RowSchema) (.flat RowSchema)) ≈
      DFOp.orderBy
        [SortKey.byExpr (size_reverseRowRhs arrRef) ascending] := by
    apply DFOp_orderBy_equiv_of_funext
    intro r1 r2
    simp [SortKey.lexCompare, SortKey.byExpr]
    rw [size_reverse_rowFuncEq arrRef r1]
    rw [size_reverse_rowFuncEq arrRef r2]
  exact consOp_equiv_of_DFOp_equiv opEq post (runPipeline pre input)

theorem size_reverse_groupBy_pipeline {In Out : Type}
    {RowSchema : Schema} {arrName : ColName}
    (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase [{ name := keyName, type := Nat }] RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (size_reverseSelectLhs keyName arrRef)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy (size_reverseSelectRhs keyName arrRef)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (size_reverse_selectFuncEq keyName arrRef)) post (runPipeline pre input)

theorem size_reverse_dropDuplicates_pipeline {In Out : Type}
    {RowSchema : Schema} {arrName : ColName}
    (keyName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (size_reverseSelectLhs keyName arrRef)) post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates (size_reverseSelectRhs keyName arrRef)) post)
      input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (size_reverse_selectFuncEq keyName arrRef)) post (runPipeline pre input)
