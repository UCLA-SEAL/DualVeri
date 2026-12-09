import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable section

def aggMinExpr {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inName α] :
    Expr (Database RowSchema) (Row [{ name := outName, type := α }]) :=
  Expr.consRow outName (Expr.min inName) Expr.nilRow

def aggMinOp {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inName α] :
    Pipeline (Database RowSchema)
      (Database [{ name := outName, type := α }]) :=
  Pipeline.consOp (DFOp.aggAll (aggMinExpr inName outName)) Pipeline.nil

def aggMinRel {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inName α] :
    Database RowSchema → Database [{ name := outName, type := α }] → Prop :=
  fun d out =>
    out = [(runExpr (aggMinExpr inName outName) d).getD
      (Row.allNull [{ name := outName, type := α }])]

def aggMinSpec {RowSchema : Schema} (inName outName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inName α] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database [{ name := outName, type := α }]) where
  op := aggMinOp inName outName
  rel := aggMinRel inName outName
  inv := by
    intro d
    rfl

theorem agg_min_exact_one_output_row {RowSchema : Schema}
    (inName outName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema inName α]
    {PreInput : Type} (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    aggMinRel inName outName (runPipeline pre input)
      (runPipeline (pre +++ (aggMinSpec inName outName).op) input) :=
  (aggMinSpec inName outName).replace pre input

end

end LeanDBProof
