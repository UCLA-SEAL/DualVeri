import LeanDBProof.PropertySkeleton.Raw.Subsump

namespace LeanDBProof.PropertySkeleton.Bundle
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # Subsump: Operator-Parameterized Bag Relations (bundled form)

  `SubsumpSpec InputKind Out` records a workload suffix (`op`, a
  pipeline — a single DFOp or Action in the common case), an
  element-level bag relation `rel : InputKind.toType → Out → Prop`
  (input data ↔ output data), and the proof that the relation holds on
  every input (the `inv` field). Because the proof is a structure
  field, every inhabitant of `SubsumpSpec` is by construction a valid
  operator-relation pair — the (op, rel) pair cannot be bundled
  without the op-local bag witness.

  The loose-argument theorem `Subsump_bag` from `Raw.Subsump` remains
  available for cases where the pieces are produced or consumed
  separately; `SubsumpSpec.replace` below is the pipeline-level lift
  specialised for the bundled form. -/

structure SubsumpSpec (InputKind : DataKind) (Out : Type) where
  op : Pipeline InputKind.toType Out
  rel : InputKind.toType → Out → Prop
  inv : ∀ d : InputKind.toType, rel d (runPipeline op d)

/-- Pipeline-level bag relation for a `SubsumpSpec`. The bundle's
    op-local `inv` field is lifted through `Subsump_bag` once, so
    every operator presented as a `SubsumpSpec` inherits the
    pipeline-level law uniformly. -/
theorem SubsumpSpec.replace
    {PreInput : Type} {InputKind : DataKind} {Out : Type}
    (spec : SubsumpSpec InputKind Out)
    (pre : Pipeline PreInput InputKind.toType) (input : PreInput) :
    spec.rel
      (runPipeline pre input)
      (runPipeline (pre +++ spec.op) input) :=
  Subsump_bag spec.op spec.rel spec.inv pre input

end LeanDBProof.PropertySkeleton.Bundle
