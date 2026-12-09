import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof
namespace PropertySkeleton
namespace Bundle

def selectSubsumpSpec {RowSchema RowSchema' : Schema}
    (expr : Expr (Row RowSchema) (Row RowSchema')) :
    SubsumpSpec (.flat RowSchema) (Database RowSchema') where
  op := .consOp (.select expr) .nil
  rel := fun input output => List.Perm output (input.filterMap (runExpr expr))
  inv := by
    intro d
    simp [runPipeline, runDFOp]

theorem select_pipeline_bag {PreInput : Type} {RowSchema RowSchema' : Schema}
    (expr : Expr (Row RowSchema) (Row RowSchema'))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    List.Perm
      (runPipeline (pre +++ Pipeline.consOp (DFOp.select expr) Pipeline.nil)
        input)
      ((runPipeline pre input).filterMap (runExpr expr)) := by
  exact (selectSubsumpSpec expr).replace pre input

end Bundle
end PropertySkeleton
end LeanDBProof
