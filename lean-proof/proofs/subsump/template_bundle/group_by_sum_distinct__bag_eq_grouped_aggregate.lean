import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

abbrev SumDistinctAggSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := α }]

noncomputable def sumDistinctAggExpr
    {RowSchema : Schema} (valName outName : ColName) (α : Type)
    [AddCommMonoid α] [DecidableEq α] [FindCol RowSchema valName α] :
    Expr (Database RowSchema) (Row (SumDistinctAggSchema outName α)) :=
  Expr.consRow outName (Expr.sumDistinct (RowSchema := RowSchema) valName)
    Expr.nilRow

noncomputable def groupBySumDistinctOp
    {RowSchema KeySchema : Schema} (key : Expr (Row RowSchema) (Row KeySchema))
    (valName outName : ColName) (α : Type)
    [DecidableEq (Row KeySchema)] [AddCommMonoid α]
    [DecidableEq α] [FindCol RowSchema valName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ SumDistinctAggSchema outName α)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (sumDistinctAggExpr valName outName α))
      Pipeline.nil)

noncomputable def GroupBySumDistinctRel
    {RowSchema KeySchema : Schema} (key : Expr (Row RowSchema) (Row KeySchema))
    (valName outName : ColName) (α : Type)
    [DecidableEq (Row KeySchema)] [AddCommMonoid α]
    [DecidableEq α] [FindCol RowSchema valName α] :
    Database RowSchema →
      Database (KeySchema ⊕ SumDistinctAggSchema outName α) → Prop :=
  fun d out =>
    List.Perm out
      (List.filterMap
        (fun pair =>
          Option.map
            (fun aggRow =>
              Row.append KeySchema (SumDistinctAggSchema outName α) pair.key aggRow)
            (runExpr (sumDistinctAggExpr valName outName α) pair.subDB))
        (Database.groupBy
          (fun row => (runExpr key row).getD (Row.allNull KeySchema)) d))

noncomputable def groupBySumDistinctSpec
    {RowSchema KeySchema : Schema} (key : Expr (Row RowSchema) (Row KeySchema))
    (valName outName : ColName) (α : Type)
    [DecidableEq (Row KeySchema)] [AddCommMonoid α]
    [DecidableEq α] [FindCol RowSchema valName α] :
    SubsumpSpec (.flat RowSchema)
      (Database (KeySchema ⊕ SumDistinctAggSchema outName α)) where
  op := groupBySumDistinctOp key valName outName α
  rel := GroupBySumDistinctRel key valName outName α
  inv := by
    intro d
    simp [GroupBySumDistinctRel, groupBySumDistinctOp, runPipeline, runDFOp]

theorem groupBySumDistinct_pipeline_bag
    {PreInput : Type} {RowSchema KeySchema : Schema}
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valName outName : ColName) (α : Type)
    [DecidableEq (Row KeySchema)] [AddCommMonoid α]
    [DecidableEq α] [FindCol RowSchema valName α] :
    GroupBySumDistinctRel key valName outName α (runPipeline pre input)
      (runPipeline (pre +++ (groupBySumDistinctSpec key valName outName α).op)
        input) := by
  exact (groupBySumDistinctSpec key valName outName α).replace pre input

end LeanDBProof
