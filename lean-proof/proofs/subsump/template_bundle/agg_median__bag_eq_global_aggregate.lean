import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

/-- The one-column output schema used by the global median aggregate. -/
def aggMedianOutSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := α }]

/-- The aggregate row expression: one cell containing Spark's median aggregate. -/
noncomputable def aggMedianAggExpr {RowSchema : Schema}
    (inName outName : ColName) {α : Type} [Field α] [LinearOrder α]
    [FindCol RowSchema inName α] :
    Expr (Database RowSchema) (Row (aggMedianOutSchema outName α)) :=
  Expr.consRow outName (Expr.median inName) Expr.nilRow

/-- The `agg_median` operator as a one-operator workload suffix. -/
noncomputable def aggMedianOp {RowSchema : Schema}
    (inName outName : ColName) {α : Type} [Field α] [LinearOrder α]
    [FindCol RowSchema inName α] :
    Pipeline (Database RowSchema) (Database (aggMedianOutSchema outName α)) :=
  Pipeline.consOp (DFOp.aggAll (aggMedianAggExpr inName outName))
    Pipeline.nil

/-- Bag relation: exactly one output row, carrying the median aggregate. -/
noncomputable def aggMedianRel {RowSchema : Schema}
    (inName outName : ColName) {α : Type} [Field α] [LinearOrder α]
    [FindCol RowSchema inName α] :
    Database RowSchema → Database (aggMedianOutSchema outName α) → Prop :=
  fun d out =>
    out.Perm [((runExpr (aggMedianAggExpr inName outName) d).getD
      (Row.allNull (aggMedianOutSchema outName α)))]

/-- Bundled subsumption specification for the global median aggregate. -/
noncomputable def aggMedianSpec {RowSchema : Schema}
    (inName outName : ColName) {α : Type} [Field α] [LinearOrder α]
    [FindCol RowSchema inName α] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (aggMedianOutSchema outName α)) where
  op := aggMedianOp inName outName
  rel := aggMedianRel inName outName
  inv := by
    intro d
    simp [aggMedianRel, aggMedianOp, aggMedianAggExpr, runPipeline, runDFOp]

/-- After any prefix, appending `agg_median` returns exactly the median row. -/
theorem agg_median_prefix_exactly_one_row {PreInput : Type}
    {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [Field α] [LinearOrder α] [FindCol RowSchema inName α]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    aggMedianRel inName outName (runPipeline pre input)
      (runPipeline (pre +++ aggMedianOp inName outName) input) := by
  exact (aggMedianSpec inName outName).replace pre input

end LeanDBProof
