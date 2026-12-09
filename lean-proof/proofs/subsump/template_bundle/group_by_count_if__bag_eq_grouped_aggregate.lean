import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

variable {RowSchema KeySchema : Schema}

noncomputable def groupByCountIfAgg (countName boolName : ColName)
    [FindCol RowSchema boolName Bool] :
    Expr (Database RowSchema) (Row [{ name := countName, type := ℕ }]) :=
  Expr.consRow countName (Expr.countIf boolName) Expr.nilRow

noncomputable def groupByCountIfOp [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName boolName : ColName) [FindCol RowSchema boolName Bool] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByCountIfAgg countName boolName))
      Pipeline.nil)

noncomputable def groupByCountIfExpected [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName boolName : ColName) [FindCol RowSchema boolName Bool]
    (db : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := countName, type := ℕ }]) :=
  (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).filterMap
    (fun group =>
      (runExpr (groupByCountIfAgg countName boolName) group.subDB).map
        (fun aggRow =>
          Row.append KeySchema [{ name := countName, type := ℕ }]
            group.key aggRow))

noncomputable def GroupByCountIfBagRel [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName boolName : ColName) [FindCol RowSchema boolName Bool] :
    Database RowSchema →
      Database (KeySchema ⊕ [{ name := countName, type := ℕ }]) → Prop :=
  fun db out => List.Perm (groupByCountIfExpected key countName boolName db) out

noncomputable def groupByCountIfSubsumpSpec [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName boolName : ColName) [FindCol RowSchema boolName Bool] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) where
  op := groupByCountIfOp key countName boolName
  rel := GroupByCountIfBagRel key countName boolName
  inv := by
    intro db
    unfold GroupByCountIfBagRel groupByCountIfOp groupByCountIfExpected
    simp [runPipeline, runDFOp, groupByCountIfAgg]

theorem group_by_count_if_bag [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName boolName : ColName) [FindCol RowSchema boolName Bool]
    {PreInput : Type} (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    GroupByCountIfBagRel key countName boolName (runPipeline pre input)
      (runPipeline (pre +++ groupByCountIfOp key countName boolName) input) := by
  exact (groupByCountIfSubsumpSpec key countName boolName).replace pre input

end LeanDBProof
