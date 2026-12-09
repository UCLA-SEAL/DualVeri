import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

abbrev AggMaxSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := α }]

def aggMaxRowExpr {RowSchema : Schema} (inName outName : ColName)
    (α : Type) [LinearOrder α] [FindCol RowSchema inName α] :
    Expr (Database RowSchema) (Row (AggMaxSchema outName α)) :=
  Expr.consRow outName
    (Expr.max (RowSchema := RowSchema) (α := α) inName)
    Expr.nilRow

def aggMaxOp {RowSchema : Schema} (inName outName : ColName)
    (α : Type) [LinearOrder α] [FindCol RowSchema inName α] :
    Pipeline (Database RowSchema) (Database (AggMaxSchema outName α)) :=
  Pipeline.consOp
    (DFOp.aggAll (aggMaxRowExpr (RowSchema := RowSchema) inName outName α))
    Pipeline.nil

def aggMaxRel {RowSchema : Schema} (inName outName : ColName)
    (α : Type) [LinearOrder α] [FindCol RowSchema inName α]
    (d : Database RowSchema) (out : Database (AggMaxSchema outName α)) : Prop :=
  List.Perm out
    [((runExpr (aggMaxRowExpr (RowSchema := RowSchema) inName outName α) d).getD
      (Row.allNull (AggMaxSchema outName α)))]

def aggMaxAllSpec {RowSchema : Schema} (inName outName : ColName)
    (α : Type) [LinearOrder α] [FindCol RowSchema inName α] :
    SubsumpSpec (DataKind.flat RowSchema) (Database (AggMaxSchema outName α)) where
  op := aggMaxOp (RowSchema := RowSchema) inName outName α
  rel := aggMaxRel (RowSchema := RowSchema) inName outName α
  inv := by
    intro d
    simp [aggMaxRel, aggMaxOp, runPipeline, runDFOp]

theorem agg_max_prefix_bag {PreInput : Type} {RowSchema : Schema}
    (inName outName : ColName) (α : Type)
    [LinearOrder α] [FindCol RowSchema inName α]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    aggMaxRel (RowSchema := RowSchema) inName outName α
      (runPipeline pre input)
      (runPipeline (pre +++ (aggMaxAllSpec
        (RowSchema := RowSchema) inName outName α).op) input) :=
  (aggMaxAllSpec (RowSchema := RowSchema) inName outName α).replace pre input

end LeanDBProof
