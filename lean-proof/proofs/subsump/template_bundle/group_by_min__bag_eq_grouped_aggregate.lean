import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable section

def groupByMinAgg {RowSchema : Schema} (aggName valName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema valName α] :
    Expr (Database RowSchema) (Row [{ name := aggName, type := α }]) :=
  Expr.consRow aggName (Expr.min valName) Expr.nilRow

def groupByMinOp {RowSchema KeySchema : Schema}
    (aggName valName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema valName α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := α }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByMinAgg aggName valName))
      Pipeline.nil)

def groupByMinRel {RowSchema KeySchema : Schema}
    (aggName valName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema valName α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (d : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := aggName, type := α }])) : Prop :=
  List.Perm out
    (List.filterMap
      (fun pair =>
        Option.map
          (fun aggRow =>
            Row.append KeySchema [{ name := aggName, type := α }]
              pair.key aggRow)
          (runExpr (groupByMinAgg aggName valName) pair.subDB))
      (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema)) d))

def groupByMinSpec {RowSchema KeySchema : Schema}
    (aggName valName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema valName α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    SubsumpSpec (.flat RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := α }])) where
  op := groupByMinOp aggName valName key
  rel := groupByMinRel aggName valName key
  inv := by
    intro d
    unfold groupByMinRel groupByMinOp
    simp [runPipeline, runDFOp]

theorem groupByMin_pipeline_bag {PreInput : Type}
    {RowSchema KeySchema : Schema}
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) (aggName valName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema valName α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    groupByMinRel aggName valName key (runPipeline pre input)
      (runPipeline (pre +++ (groupByMinSpec aggName valName key).op)
        input) :=
  (groupByMinSpec aggName valName key).replace pre input

end

end LeanDBProof
