import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

def dropnaSubsumpSpec (RowSchema : Schema)
    (subsetChecks : List (Expr (Row RowSchema) Bool)) (threshold : ℕ) :
    SubsumpSpec (.flat RowSchema) (Database RowSchema) where
  op := .consOp (.dropna subsetChecks threshold) .nil
  rel := fun d out => out.Subperm d
  inv := by
    intro d
    simp only [runPipeline, runDFOp]
    exact List.Sublist.subperm List.filter_sublist

theorem dropna_pipeline_subperm {PreInput : Type} {RowSchema : Schema}
    (subsetChecks : List (Expr (Row RowSchema) Bool)) (threshold : ℕ)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (runPipeline
        (pre +++ Pipeline.consOp (DFOp.dropna subsetChecks threshold)
          Pipeline.nil)
        input).Subperm (runPipeline pre input) :=
  (dropnaSubsumpSpec RowSchema subsetChecks threshold).replace pre input

end LeanDBProof
