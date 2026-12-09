import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

variable {RowSchema : Schema}
variable (name : ColName)
variable {α : Type} [DecidableEq α]
variable [finder : FindCol RowSchema name α]
variable (toReplace newValue : α)

/-- The row-level transform performed by `DFOp.replace`. -/
def replaceRow : Row RowSchema → Row RowSchema :=
  Row.transformAtCol
    (FindCol.proof (RowSchema := RowSchema) (name := name) (ColType := α))
    (Option.map fun v => if v = toReplace then newValue else v)

/-- Bundled one-step bag law for `DFOp.replace`. -/
def replaceSubsumpSpec :
    SubsumpSpec (DataKind.flat RowSchema) (Database RowSchema) where
  op := Pipeline.consOp (DFOp.replace name toReplace newValue) Pipeline.nil
  rel := fun d out => out.Perm (d.map (replaceRow name toReplace newValue))
  inv := by
    intro d
    exact List.Perm.refl _

/-- Appending `DFOp.replace` maps every row and preserves bag multiplicities. -/
theorem replace_pipeline_perm {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (runPipeline
      (pre +++ Pipeline.consOp (DFOp.replace name toReplace newValue) Pipeline.nil)
      input).Perm
      ((runPipeline pre input).map (replaceRow name toReplace newValue)) := by
  exact (replaceSubsumpSpec name toReplace newValue).replace pre input

end LeanDBProof
