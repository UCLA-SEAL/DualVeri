import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

noncomputable section

abbrev AggSumSchema (sumName : ColName) (α : Type) : Schema :=
  [{ name := sumName, type := α }]

def agg_sum_expr {RowSchema : Schema} (inName outName : ColName)
    (α : Type) [AddCommMonoid α]
    [finder : FindCol RowSchema inName α] :
    Expr (Database RowSchema) (Row (AggSumSchema outName α)) :=
  Expr.consRow outName (Expr.sum inName : Expr (Database RowSchema) α)
    Expr.nilRow

def agg_sum {RowSchema : Schema} (inName outName : ColName)
    (α : Type) [AddCommMonoid α]
    [finder : FindCol RowSchema inName α] :
    DFOp (.flat RowSchema) (.flat (AggSumSchema outName α)) :=
  DFOp.aggAll (agg_sum_expr inName outName α)

def AggSumBagRel {RowSchema : Schema} (inName outName : ColName)
    (α : Type) [AddCommMonoid α]
    [finder : FindCol RowSchema inName α]
    (inputRows : Database RowSchema)
    (outputRows : Database (AggSumSchema outName α)) : Prop :=
  List.Perm outputRows
    [((some ((inputRows.skipNullColumn finder.proof : List α).sum)), ())]

theorem agg_sum_exactly_one_output_row {In : Type} {RowSchema : Schema}
    (pre : Pipeline In (Database RowSchema)) (input : In)
    (inName outName : ColName) (α : Type) [AddCommMonoid α]
    [finder : FindCol RowSchema inName α] :
    let D := runPipeline pre input
    AggSumBagRel inName outName α D (runDFOp (agg_sum inName outName α) D) := by
  intro D
  unfold AggSumBagRel agg_sum agg_sum_expr AggSumSchema
  unfold runDFOp runExpr
  rfl

end

end LeanDBProof
