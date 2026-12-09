import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

def size_filter_reverse_negativeLhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.compose
        (Expr.id : Expr (List (Option Int)) (List (Option Int)))
        (Expr.reverse : Expr (List (Option Int)) (List (Option Int))))
      (Expr.lt
        (Expr.id : Expr (Option Int) (Option Int))
        (Expr.lit (some (0 : Int)))))
    (Expr.size : Expr (List (Option Int)) Nat)

def size_filter_reverse_negativeRhs :
    Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.id : Expr (List (Option Int)) (List (Option Int)))
      (Expr.lt
        (Expr.id : Expr (Option Int) (Option Int))
        (Expr.lit (some (0 : Int)))))
    (Expr.size : Expr (List (Option Int)) Nat)

theorem size_filter_reverse_negative_funcEq :
    size_filter_reverse_negativeLhs ≃ size_filter_reverse_negativeRhs := by
  intro xs
  simp [size_filter_reverse_negativeLhs, size_filter_reverse_negativeRhs,
    runExpr]

private theorem runPipeline_context_of_DFOp_equiv
    {In Out : Type} {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt)
    (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out)
    (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv h post (runPipeline pre input)

private def size_filter_reverse_negativeLhsOn {RowSchema : Schema}
    {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef) size_filter_reverse_negativeLhs

private def size_filter_reverse_negativeRhsOn {RowSchema : Schema}
    {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) Nat :=
  Expr.compose (Expr.col arrRef) size_filter_reverse_negativeRhs

private theorem size_filter_reverse_negative_on_funcEq {RowSchema : Schema}
    {arrName : ColName}
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    size_filter_reverse_negativeLhsOn arrRef ≃
      size_filter_reverse_negativeRhsOn arrRef := by
  intro row
  cases hcol : Row.getCol arrRef row with
  | none =>
      simp [size_filter_reverse_negativeLhsOn,
        size_filter_reverse_negativeRhsOn, runExpr, hcol]
  | some xs =>
      have h := size_filter_reverse_negative_funcEq xs
      simp [size_filter_reverse_negativeLhsOn,
        size_filter_reverse_negativeRhsOn, runExpr, hcol, h]

private def size_filter_reverse_negativeLhsRow {RowSchema : Schema}
    {arrName : ColName} (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName
    (size_filter_reverse_negativeLhsOn arrRef)
    Expr.nilRow

private def size_filter_reverse_negativeRhsRow {RowSchema : Schema}
    {arrName : ColName} (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName
    (size_filter_reverse_negativeRhsOn arrRef)
    Expr.nilRow

private theorem size_filter_reverse_negative_row_funcEq {RowSchema : Schema}
    {arrName : ColName} (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int))) :
    size_filter_reverse_negativeLhsRow outName arrRef ≃
      size_filter_reverse_negativeRhsRow outName arrRef := by
  intro row
  have h := size_filter_reverse_negative_on_funcEq arrRef row
  cases hl : runExpr (size_filter_reverse_negativeLhsOn arrRef) row with
  | none =>
      cases hr : runExpr (size_filter_reverse_negativeRhsOn arrRef) row with
      | none =>
          simp [size_filter_reverse_negativeLhsRow,
            size_filter_reverse_negativeRhsRow, runExpr, hl, hr]
      | some v =>
          simp [hl, hr] at h
  | some v =>
      cases hr : runExpr (size_filter_reverse_negativeRhsOn arrRef) row with
      | none =>
          simp [hl, hr] at h
      | some w =>
          simp [size_filter_reverse_negativeLhsRow,
            size_filter_reverse_negativeRhsRow, runExpr, hl, hr] at h ⊢
          cases h
          rfl

theorem size_filter_reverse_negative_withColumnUpdate
    {In Out : Type} {RowSchema : Schema} {arrName : ColName}
    {targetName : ColName} {OldType : Type}
    [finder : FindCol RowSchema targetName OldType]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (Schema.replaceAt finder.proof Nat)) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate targetName
          (size_filter_reverse_negativeLhsOn arrRef))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnUpdate targetName
          (size_filter_reverse_negativeRhsOn arrRef))
        post)
      input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_withColumnUpdate_equiv_of_funext targetName
      (size_filter_reverse_negative_on_funcEq arrRef))
    pre post input

theorem size_filter_reverse_negative_withColumnAdd
    {In Out : Type} {RowSchema : Schema} {arrName : ColName}
    (newName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database (RowSchema ⊕ [{ name := newName, type := Nat }])) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName
          (size_filter_reverse_negativeLhsOn arrRef))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd newName
          (size_filter_reverse_negativeRhsOn arrRef))
        post)
      input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_withColumnAdd_equiv_of_funext newName
      (size_filter_reverse_negative_on_funcEq arrRef))
    pre post input

theorem size_filter_reverse_negative_select
    {In Out : Type} {RowSchema : Schema} {arrName : ColName}
    (outName : ColName)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (Database [{ name := outName, type := Nat }]) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (size_filter_reverse_negativeLhsRow outName arrRef))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.select
          (size_filter_reverse_negativeRhsRow outName arrRef))
        post)
      input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_select_equiv_of_funext
      (size_filter_reverse_negative_row_funcEq outName arrRef))
    pre post input

theorem size_filter_reverse_negative_orderBy
    {In Out : Type} {RowSchema : Schema} {arrName : ColName}
    (ascending : Bool)
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_filter_reverse_negativeLhsOn arrRef) ascending])
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.orderBy
          [SortKey.byExpr
            (size_filter_reverse_negativeRhsOn arrRef) ascending])
        post)
      input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_orderBy_equiv_of_funext (by
      intro r1 r2
      have h1 := size_filter_reverse_negative_on_funcEq arrRef r1
      have h2 := size_filter_reverse_negative_on_funcEq arrRef r2
      simp [SortKey.lexCompare, SortKey.byExpr, h1, h2]))
    pre post input

theorem size_filter_reverse_negative_groupBy
    {In Out : Type} {RowSchema : Schema} {arrName : ColName}
    (keyName : ColName)
    [DecidableEq (Row [{ name := keyName, type := Nat }])]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline
      (GroupedDatabase [{ name := keyName, type := Nat }] RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_filter_reverse_negativeLhsRow keyName arrRef))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.groupBy
          (size_filter_reverse_negativeRhsRow keyName arrRef))
        post)
      input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_groupBy_equiv_of_funext
      (size_filter_reverse_negative_row_funcEq keyName arrRef))
    pre post input

theorem size_filter_reverse_negative_dropDuplicates
    {In Out : Type} {RowSchema : Schema} {arrName : ColName}
    (keyName : ColName)
    [DecidableEq (Row [{ name := keyName, type := Nat }])]
    (arrRef : ColumnRef RowSchema arrName (List (Option Int)))
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (input : In) :
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_filter_reverse_negativeLhsRow keyName arrRef))
        post)
      input =
    runPipeline
      (pre +++ Pipeline.consOp
        (DFOp.dropDuplicates
          (size_filter_reverse_negativeRhsRow keyName arrRef))
        post)
      input := by
  exact runPipeline_context_of_DFOp_equiv
    (DFOp_dropDuplicates_equiv_of_funext
      (size_filter_reverse_negative_row_funcEq keyName arrRef))
    pre post input

end LeanDBProof
