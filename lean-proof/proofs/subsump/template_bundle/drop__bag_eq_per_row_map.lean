import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

def dropSubsumpSpec {RowSchema : Schema} (name : ColName) :
    SubsumpSpec (.flat RowSchema) (Database (Schema.dropAll name RowSchema)) where
  op := Pipeline.consOp (DFOp.drop name) Pipeline.nil
  rel := fun d out => List.Perm out (d.map (Row.dropAll name))
  inv := by
    intro d
    simp [runPipeline, runDFOp]

theorem drop_pipeline_bag {PreInput : Type} {RowSchema : Schema}
    (name : ColName) (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    List.Perm
      (runPipeline (pre +++ Pipeline.consOp (DFOp.drop name) Pipeline.nil)
        input)
      ((runPipeline pre input).map (Row.dropAll name)) :=
  (dropSubsumpSpec name).replace pre input

end LeanDBProof
