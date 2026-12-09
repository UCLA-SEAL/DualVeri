import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

/-- The single-operator suffix consisting of Spark/DataFrame `offset n`. -/
def offsetOp (RowSchema : Schema) (n : Nat) :
    Pipeline (Database RowSchema) (Database RowSchema) :=
  Pipeline.consOp (DFOp.offset n) Pipeline.nil

/-- `offset` only removes rows: its output is a sub-multiset of its input. -/
def offsetSubsumpSpec (RowSchema : Schema) (n : Nat) :
    SubsumpSpec (DataKind.flat RowSchema) (Database RowSchema) where
  op := offsetOp RowSchema n
  rel := fun input output => output.Subperm input
  inv := by
    intro d
    exact (List.drop_sublist n d).subperm

/-- After any prefix, `offset n` returns rows drawn from the prefix result. -/
theorem offset_subperm_after_prefix {RowSchema : Schema} (n : Nat)
    {PreInput : Type} (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    (runPipeline (pre +++ offsetOp RowSchema n) input).Subperm
      (runPipeline pre input) :=
  (offsetSubsumpSpec RowSchema n).replace pre input

end LeanDBProof
