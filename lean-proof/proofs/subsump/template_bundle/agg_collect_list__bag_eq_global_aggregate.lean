import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace AggCollectListProof

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable section

def collectListAggExpr {RowSchema : Schema} (inName outName : ColName)
    {α : Type} [FindCol RowSchema inName α] :
    Expr (Database RowSchema) (Row [{ name := outName, type := List α }]) :=
  Expr.consRow outName (Expr.collectList inName) Expr.nilRow

def aggCollectListOp {RowSchema : Schema} (inName outName : ColName)
    {α : Type} [FindCol RowSchema inName α] :
    Pipeline (Database RowSchema)
      (Database [{ name := outName, type := List α }]) :=
  Pipeline.consOp (DFOp.aggAll (collectListAggExpr inName outName))
    Pipeline.nil

def collectListExpected {RowSchema : Schema} (inName outName : ColName)
    {α : Type} [FindCol RowSchema inName α]
    (d : Database RowSchema) :
    Row [{ name := outName, type := List α }] :=
  (runExpr (collectListAggExpr inName outName) d).getD
    (Row.allNull [{ name := outName, type := List α }])

def aggCollectListRel {RowSchema : Schema} (inName outName : ColName)
    {α : Type} [FindCol RowSchema inName α]
    (d : Database RowSchema)
    (out : Database [{ name := outName, type := List α }]) : Prop :=
  List.Perm out [collectListExpected inName outName d]

def aggCollectListSpec {RowSchema : Schema} (inName outName : ColName)
    {α : Type} [FindCol RowSchema inName α] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database [{ name := outName, type := List α }]) where
  op := aggCollectListOp inName outName
  rel := aggCollectListRel inName outName
  inv := by
    intro d
    unfold aggCollectListRel collectListExpected aggCollectListOp
    unfold collectListAggExpr runPipeline
    rfl

theorem agg_collect_list_prefix_exact {PreInput : Type}
    {RowSchema : Schema} (inName outName : ColName)
    {α : Type} [FindCol RowSchema inName α]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    aggCollectListRel inName outName (runPipeline pre input)
      (runPipeline (pre +++ (aggCollectListSpec inName outName).op) input) :=
  (aggCollectListSpec inName outName).replace pre input

end

end AggCollectListProof
