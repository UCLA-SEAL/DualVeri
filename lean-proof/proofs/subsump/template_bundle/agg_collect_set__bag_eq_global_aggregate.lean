import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace AggCollectSetProof

variable {RowSchema : Schema} {α : Type}
variable (inName outName : ColName)
variable [DecidableEq α] [FindCol RowSchema inName α]

abbrev CollectSetSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := List α }]

abbrev collectSetRow (d : Database RowSchema) :
    Row (CollectSetSchema outName α) :=
  (some ((Database.skipNullColumn d
    (FindCol.proof : ColumnRef RowSchema inName α)).eraseDups), ())

abbrev collectSetAggExpr :
    Expr (Database RowSchema) (Row (CollectSetSchema outName α)) :=
  Expr.consRow outName (Expr.collectSet inName (ColType := α)) Expr.nilRow

abbrev aggCollectSetOp :
    Pipeline (Database RowSchema) (Database (CollectSetSchema outName α)) :=
  Pipeline.consOp
    (DFOp.aggAll
      (collectSetAggExpr (RowSchema := RowSchema) (α := α) inName outName))
    Pipeline.nil

abbrev aggCollectSetRel
    (d : Database RowSchema)
    (out : Database (CollectSetSchema outName α)) : Prop :=
  out = [collectSetRow (RowSchema := RowSchema) (α := α) inName outName d]

def aggCollectSetSpec :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (CollectSetSchema outName α)) where
  op := aggCollectSetOp (RowSchema := RowSchema) (α := α) inName outName
  rel := aggCollectSetRel (RowSchema := RowSchema) (α := α) inName outName
  inv := by
    intro d
    rfl

theorem agg_collect_set_pipeline
    {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    aggCollectSetRel (RowSchema := RowSchema) (α := α) inName outName
      (runPipeline pre input)
      (runPipeline (pre +++
        (aggCollectSetOp (RowSchema := RowSchema) (α := α) inName outName))
        input) :=
  (aggCollectSetSpec (RowSchema := RowSchema) (α := α) inName outName).replace
    pre input

end AggCollectSetProof
