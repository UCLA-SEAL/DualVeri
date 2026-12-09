import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

def aggAvgRow {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [Field α] [FindCol RowSchema inName α] :
    Expr (Database RowSchema) (Row [{ name := outName, type := α }]) :=
  Expr.consRow outName (Expr.avg inName) Expr.nilRow

def aggAvgOp {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [Field α] [FindCol RowSchema inName α] :
    Pipeline (Database RowSchema)
      (Database [{ name := outName, type := α }]) :=
  Pipeline.consOp (DFOp.aggAll (aggAvgRow inName outName)) Pipeline.nil

def aggAvgRel {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [Field α] [FindCol RowSchema inName α]
    (d : Database RowSchema)
    (out : Database [{ name := outName, type := α }]) : Prop :=
  List.Perm out [(runExpr (Expr.avg inName) d, ())]

def aggAvgAllSpec {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [Field α] [FindCol RowSchema inName α] :
    SubsumpSpec (.flat RowSchema)
      (Database [{ name := outName, type := α }]) where
  op := aggAvgOp inName outName
  rel := aggAvgRel inName outName
  inv := by
    intro d
    simp [aggAvgRel, aggAvgOp, aggAvgRow, runPipeline, runDFOp, runExpr]

theorem agg_avg_prefix_bag {PreInput : Type} {RowSchema : Schema}
    (inName outName : ColName) {α : Type} [Field α]
    [FindCol RowSchema inName α]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    aggAvgRel inName outName (runPipeline pre input)
      (runPipeline (pre +++ (aggAvgAllSpec inName outName).op) input) := by
  exact (aggAvgAllSpec inName outName).replace pre input

end LeanDBProof
