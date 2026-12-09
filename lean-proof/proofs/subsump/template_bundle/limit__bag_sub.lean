import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

/-- Bundled subsumption law for `limit`: every emitted row occurs in the
input with no greater multiplicity. -/
def limitSubsumpSpec (RowSchema : Schema) (n : Nat) :
    SubsumpSpec (.flat RowSchema) (Database RowSchema) where
  op := .consOp (DFOp.limit n) .nil
  rel := fun input output => output.Subperm input
  inv := by
    intro d
    exact (List.take_sublist n d).subperm

/-- Appending a `limit` operator after any prefix can only subsume rows. -/
theorem limit_pipeline_subperm
    {PreInput : Type} {RowSchema : Schema} (n : Nat)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (runPipeline (pre +++ Pipeline.consOp (DFOp.limit n) Pipeline.nil)
        input).Subperm (runPipeline pre input) := by
  simpa [limitSubsumpSpec] using
    (limitSubsumpSpec RowSchema n).replace pre input

end LeanDBProof
