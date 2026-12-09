import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

def toDFPermSpec {RowSchema : Schema} (names : List ColName)
    (arity : names.length = RowSchema.length) :
    SubsumpSpec (.flat RowSchema) (Database (RowSchema.withNames names)) where
  op := .consOp (DFOp.toDF names arity) .nil
  rel := fun d out => List.Perm (d.map (Row.withNames names)) out
  inv := by
    intro d
    simp [runPipeline, runDFOp]

theorem toDF_prefix_perm {RowSchema : Schema} (names : List ColName)
    (arity : names.length = RowSchema.length) {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    List.Perm ((runPipeline pre input).map (Row.withNames names))
      (runPipeline (pre +++ (toDFPermSpec names arity).op) input) :=
  (toDFPermSpec names arity).replace pre input

end LeanDBProof
