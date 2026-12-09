import LeanDBProof.Lemma

open LeanDBProof

namespace size_array_distinct_reverse_invariant

def Lhs : Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.compose
      (Expr.compose Expr.id Expr.reverse)
      Expr.arrayDistinct)
    Expr.size

def Rhs : Expr (List (Option Int)) Nat :=
  Expr.compose
    (Expr.compose Expr.id Expr.arrayDistinct)
    Expr.size

theorem funcEq : Lhs ≃ Rhs := by
  intro xs
  simp [Lhs, Rhs, runExpr]
  exact @Perm.eraseDups_length_eq (Option Int)
    (instBEqOfDecidableEq : BEq (Option Int))
    (inferInstance : @LawfulBEq (Option Int)
      (instBEqOfDecidableEq : BEq (Option Int)))
    (l1 := xs.reverse) (l2 := xs) (List.reverse_perm xs)

theorem liftedEq {α : Type} (e : Expr α (List (Option Int))) :
    Expr.compose e Lhs ≃ Expr.compose e Rhs := by
  intro x
  cases h : runExpr e x with
  | none => simp [runExpr, h]
  | some xs => simp [runExpr, h, funcEq xs]

def rowExpr {RowSchema : Schema} (outName : ColName)
    (e : Expr (Row RowSchema) (List (Option Int)))
    (side : Expr (List (Option Int)) Nat) :
    Expr (Row RowSchema) (Row [{ name := outName, type := Nat }]) :=
  Expr.consRow outName (Expr.compose e side) Expr.nilRow

theorem rowEq {RowSchema : Schema} (outName : ColName)
    (e : Expr (Row RowSchema) (List (Option Int))) :
    rowExpr outName e Lhs ≃ rowExpr outName e Rhs := by
  intro row
  cases h : runExpr e row with
  | none => simp [rowExpr, runExpr, h]
  | some xs => simp [rowExpr, runExpr, h, funcEq xs]

theorem pipeline_congr {In Out : Type} {InputKind OutputKind : DataKind}
    {op opAlt : DFOp InputKind OutputKind}
    (h : op ≈ opAlt) (pre : Pipeline In InputKind.toType)
    (post : Pipeline OutputKind.toType Out) (input : In) :
    runPipeline (pre +++ Pipeline.consOp op post) input =
      runPipeline (pre +++ Pipeline.consOp opAlt post) input := by
  rw [runPipeline_append, runPipeline_append]
  exact consOp_equiv_of_DFOp_equiv h post (runPipeline pre input)

theorem withColumnUpdate_pipeline {In Out : Type} {RowSchema : Schema}
    (outName : ColName) {oldType : Type}
    [finder : FindCol RowSchema outName oldType]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (Schema.replaceAt finder.proof Nat)) Out)
    (e : Expr (Row RowSchema) (List (Option Int))) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate outName (Expr.compose e Lhs)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnUpdate outName (Expr.compose e Rhs)) post) input := by
  exact pipeline_congr
    (DFOp_withColumnUpdate_equiv_of_funext outName (liftedEq e)) pre post input

theorem withColumnAdd_pipeline {In Out : Type} {RowSchema : Schema}
    (outName : ColName) (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database (RowSchema ⊕ [{ name := outName, type := Nat }])) Out)
    (e : Expr (Row RowSchema) (List (Option Int))) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd outName (Expr.compose e Lhs)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.withColumnAdd outName (Expr.compose e Rhs)) post) input := by
  exact pipeline_congr
    (DFOp_withColumnAdd_equiv_of_funext outName (liftedEq e)) pre post input

theorem select_pipeline {In Out : Type} {RowSchema : Schema}
    (outName : ColName) (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database [{ name := outName, type := Nat }]) Out)
    (e : Expr (Row RowSchema) (List (Option Int))) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (rowExpr outName e Lhs)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.select (rowExpr outName e Rhs)) post) input := by
  exact pipeline_congr (DFOp_select_equiv_of_funext (rowEq outName e))
    pre post input

theorem orderBy_pipeline {In Out : Type} {RowSchema : Schema}
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (e : Expr (Row RowSchema) (List (Option Int))) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr (Expr.compose e Lhs) true]) post)
      input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.orderBy [SortKey.byExpr (Expr.compose e Rhs) true]) post)
      input := by
  refine pipeline_congr (DFOp_orderBy_equiv_of_funext ?_) pre post input
  intro r1 r2
  simp [SortKey.lexCompare, SortKey.byExpr, liftedEq e r1, liftedEq e r2]

theorem groupBy_pipeline {In Out : Type} {RowSchema : Schema}
    (outName : ColName) [DecidableEq (Row [{ name := outName, type := Nat }])]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline ((DataKind.grouped
      [{ name := outName, type := Nat }] RowSchema).toType) Out)
    (e : Expr (Row RowSchema) (List (Option Int))) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (rowExpr outName e Lhs)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.groupBy (rowExpr outName e Rhs)) post) input := by
  exact pipeline_congr (DFOp_groupBy_equiv_of_funext (rowEq outName e))
    pre post input

theorem dropDuplicates_pipeline {In Out : Type} {RowSchema : Schema}
    (outName : ColName) [DecidableEq (Row [{ name := outName, type := Nat }])]
    (pre : Pipeline In (Database RowSchema))
    (post : Pipeline (Database RowSchema) Out)
    (e : Expr (Row RowSchema) (List (Option Int))) (input : In) :
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (rowExpr outName e Lhs)) post) input =
    runPipeline (pre +++ Pipeline.consOp
      (DFOp.dropDuplicates (rowExpr outName e Rhs)) post) input := by
  exact pipeline_congr
    (DFOp_dropDuplicates_equiv_of_funext (rowEq outName e)) pre post input

end size_array_distinct_reverse_invariant
