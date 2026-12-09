import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace AggSumSubsump

noncomputable section

abbrev AggSchema (outCol : ColName) (α : Type) : Schema :=
  [{ name := outCol, type := α }]

def aggSumExpr {RowSchema : Schema} {α : Type} [AddCommMonoid α]
    (inCol outCol : ColName) [FindCol RowSchema inCol α] :
    Expr (Database RowSchema) (Row (AggSchema outCol α)) :=
  Expr.consRow outCol (Expr.sum (RowSchema := RowSchema) inCol) Expr.nilRow

def aggSumOp {RowSchema : Schema} {α : Type} [AddCommMonoid α]
    (inCol outCol : ColName) [FindCol RowSchema inCol α] :
    Pipeline (Database RowSchema) (Database (AggSchema outCol α)) :=
  Pipeline.consOp (DFOp.aggAll (aggSumExpr inCol outCol)) Pipeline.nil

def aggSumRel {RowSchema : Schema} {α : Type} [AddCommMonoid α]
    (inCol outCol : ColName) [FindCol RowSchema inCol α]
    (d : Database RowSchema) (out : Database (AggSchema outCol α)) : Prop :=
  out.Perm [
    (runExpr
        (aggSumExpr (RowSchema := RowSchema) (α := α) inCol outCol)
        d).getD (Row.allNull (AggSchema outCol α))]

theorem aggSumInv {RowSchema : Schema} {α : Type} [AddCommMonoid α]
    (inCol outCol : ColName) [FindCol RowSchema inCol α]
    (d : Database RowSchema) :
    aggSumRel (RowSchema := RowSchema) (α := α) inCol outCol d
      (runPipeline (aggSumOp inCol outCol) d) := by
  unfold aggSumRel aggSumOp
  simp [runPipeline, runDFOp]

def aggSumSpec {RowSchema : Schema} {α : Type} [AddCommMonoid α]
    (inCol outCol : ColName) [FindCol RowSchema inCol α] :
    SubsumpSpec (.flat RowSchema) (Database (AggSchema outCol α)) where
  op := aggSumOp inCol outCol
  rel := aggSumRel inCol outCol
  inv := aggSumInv inCol outCol

theorem agg_sum_subsump {RowSchema : Schema} {α : Type} [AddCommMonoid α]
    (inCol outCol : ColName) [FindCol RowSchema inCol α]
    {PreInput : Type} (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    aggSumRel (RowSchema := RowSchema) (α := α) inCol outCol
      (runPipeline pre input)
      (runPipeline (pre +++ (aggSumSpec inCol outCol).op) input) := by
  exact (aggSumSpec inCol outCol).replace pre input

end

end AggSumSubsump
