import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable def withColumnRenamedBagSpec
    {RowSchema : Schema} (oldName newName : ColName) :
    SubsumpSpec (.flat RowSchema)
      (Database (Schema.renameAll oldName newName RowSchema)) where
  op := .consOp (DFOp.withColumnRenamed oldName newName) .nil
  rel := fun d out => (d.map (Row.renameAll oldName newName)).Perm out
  inv := by
    intro d
    rfl

theorem withColumnRenamed_bag_after_prefix
    {PreInput : Type} {RowSchema : Schema}
    (oldName newName : ColName)
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    ((runPipeline pre input).map (Row.renameAll oldName newName)).Perm
      (runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.withColumnRenamed oldName newName) Pipeline.nil)
        input) := by
  exact (withColumnRenamedBagSpec oldName newName).replace pre input

end LeanDBProof
