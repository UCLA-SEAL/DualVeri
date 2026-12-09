import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

noncomputable def array_position_zero_double_reverseLhs :
    Expr (List (Option Int)) (Option Nat) :=
  Expr.arrayPosition
    (Expr.compose
      (Expr.compose (Expr.id : Expr (List (Option Int)) (List (Option Int)))
        (Expr.reverse : Expr (List (Option Int)) (List (Option Int))))
      (Expr.reverse : Expr (List (Option Int)) (List (Option Int))))
    (Expr.lit (some (0 : Int)))

noncomputable def array_position_zero_double_reverseRhs :
    Expr (List (Option Int)) (Option Nat) :=
  Expr.arrayPosition
    (Expr.id : Expr (List (Option Int)) (List (Option Int)))
    (Expr.lit (some (0 : Int)))

theorem array_position_zero_double_reverse_funcEq :
    array_position_zero_double_reverseLhs ≃
      array_position_zero_double_reverseRhs := by
  intro xs
  dsimp [array_position_zero_double_reverseLhs,
    array_position_zero_double_reverseRhs, runExpr]
  simp

noncomputable def array_position_zero_double_reverseRowLhs
    {RowSchema : Schema} [FindCol RowSchema "arr" (List (Option Int))] :
    Expr (Row RowSchema) (Option Nat) :=
  Expr.compose (Expr.byName "arr") array_position_zero_double_reverseLhs

noncomputable def array_position_zero_double_reverseRowRhs
    {RowSchema : Schema} [FindCol RowSchema "arr" (List (Option Int))] :
    Expr (Row RowSchema) (Option Nat) :=
  Expr.compose (Expr.byName "arr") array_position_zero_double_reverseRhs

theorem array_position_zero_double_reverse_rowFuncEq
    {RowSchema : Schema} [FindCol RowSchema "arr" (List (Option Int))] :
    (array_position_zero_double_reverseRowLhs :
      Expr (Row RowSchema) (Option Nat)) ≃
      array_position_zero_double_reverseRowRhs := by
  intro row
  dsimp [array_position_zero_double_reverseRowLhs,
    array_position_zero_double_reverseRowRhs, runExpr]
  cases runExpr (Expr.byName "arr") row with
  | none => simp
  | some xs => simp [array_position_zero_double_reverse_funcEq xs]

noncomputable def array_position_zero_double_reverseSelectLhs
    {RowSchema : Schema} [FindCol RowSchema "arr" (List (Option Int))]
    (name : ColName) :
    Expr (Row RowSchema) (Row [{ name := name, type := Option Nat }]) :=
  Expr.consRow name array_position_zero_double_reverseRowLhs Expr.nilRow

noncomputable def array_position_zero_double_reverseSelectRhs
    {RowSchema : Schema} [FindCol RowSchema "arr" (List (Option Int))]
    (name : ColName) :
    Expr (Row RowSchema) (Row [{ name := name, type := Option Nat }]) :=
  Expr.consRow name array_position_zero_double_reverseRowRhs Expr.nilRow

theorem array_position_zero_double_reverse_selectFuncEq
    {RowSchema : Schema} [FindCol RowSchema "arr" (List (Option Int))]
    (name : ColName) :
    array_position_zero_double_reverseSelectLhs (RowSchema := RowSchema) name ≃
      array_position_zero_double_reverseSelectRhs (RowSchema := RowSchema) name := by
  intro row
  dsimp [array_position_zero_double_reverseSelectLhs,
    array_position_zero_double_reverseSelectRhs, runExpr]
  simp [array_position_zero_double_reverse_rowFuncEq row]

theorem array_position_zero_double_reverse_withColumnUpdate
    {RowSchema : Schema} {In Out γ : Type} (name : ColName)
    [FindCol RowSchema "arr" (List (Option Int))]
    [finder : FindCol RowSchema name γ]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt finder.proof (Option Nat))) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (array_position_zero_double_reverseRowLhs :
            Expr (Row RowSchema) (Option Nat))) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate name
          (array_position_zero_double_reverseRowRhs :
            Expr (Row RowSchema) (Option Nat))) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext name
      array_position_zero_double_reverse_rowFuncEq) post) (runPipeline pre input)

theorem array_position_zero_double_reverse_withColumnAdd
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := name, type := Option Nat }])) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (array_position_zero_double_reverseRowLhs :
            Expr (Row RowSchema) (Option Nat))) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd name
          (array_position_zero_double_reverseRowRhs :
            Expr (Row RowSchema) (Option Nat))) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext name
      array_position_zero_double_reverse_rowFuncEq) post) (runPipeline pre input)

theorem array_position_zero_double_reverse_select
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [{ name := name, type := Option Nat }]) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (array_position_zero_double_reverseSelectLhs
            (RowSchema := RowSchema) name)) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (array_position_zero_double_reverseSelectRhs
            (RowSchema := RowSchema) name)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (array_position_zero_double_reverse_selectFuncEq name)) post)
    (runPipeline pre input)

theorem array_position_zero_double_reverse_orderBy
    {RowSchema : Schema} {In Out : Type} (ascending : Bool)
    [FindCol RowSchema "arr" (List (Option Int))]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (array_position_zero_double_reverseRowLhs :
              Expr (Row RowSchema) (Option Nat)) ascending]) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (array_position_zero_double_reverseRowRhs :
              Expr (Row RowSchema) (Option Nat)) ascending]) post) input := by
  rw [runPipeline_append, runPipeline_append]
  have opEq :
      (DFOp.orderBy
        [SortKey.byExpr
          (array_position_zero_double_reverseRowLhs :
            Expr (Row RowSchema) (Option Nat)) ascending] :
        DFOp (.flat RowSchema) (.flat RowSchema)) ≈
        DFOp.orderBy
          [SortKey.byExpr
            (array_position_zero_double_reverseRowRhs :
              Expr (Row RowSchema) (Option Nat)) ascending] := by
    apply DFOp_orderBy_equiv_of_funext
    intro r1 r2
    cases ascending <;>
      simp [SortKey.lexCompare, SortKey.byExpr,
        array_position_zero_double_reverse_rowFuncEq r1,
        array_position_zero_double_reverse_rowFuncEq r2]
  exact (consOp_equiv_of_DFOp_equiv opEq post) (runPipeline pre input)

theorem array_position_zero_double_reverse_groupBy
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [FindCol RowSchema "arr" (List (Option Int))]
    [DecidableEq (Row [{ name := name, type := Option Nat }])]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase [{ name := name, type := Option Nat }] RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (array_position_zero_double_reverseSelectLhs
            (RowSchema := RowSchema) name)) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (array_position_zero_double_reverseSelectRhs
            (RowSchema := RowSchema) name)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (array_position_zero_double_reverse_selectFuncEq name)) post)
    (runPipeline pre input)

theorem array_position_zero_double_reverse_dropDuplicates
    {RowSchema : Schema} {In Out : Type} (name : ColName)
    [FindCol RowSchema "arr" (List (Option Int))]
    [DecidableEq (Row [{ name := name, type := Option Nat }])]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (array_position_zero_double_reverseSelectLhs
            (RowSchema := RowSchema) name)) post) input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (array_position_zero_double_reverseSelectRhs
            (RowSchema := RowSchema) name)) post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact (consOp_equiv_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (array_position_zero_double_reverse_selectFuncEq name)) post)
    (runPipeline pre input)
