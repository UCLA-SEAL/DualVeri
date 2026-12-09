import LeanDBProof.PropertySkeleton.Raw.Card

namespace LeanDBProof.PropertySkeleton.Bundle
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # Card: Operator-Parameterized Cardinality Relations (bundled form)

  `CardSpec InputKind Out` records a workload suffix (`op`, a
  pipeline — a single DFOp or Action in the common case), a way to
  read a cardinality off its output (`outCard`), a cardinality
  relation `rel : Nat → Nat → Prop` (input row count ↔ output
  cardinality), and the proof that the relation holds on every input
  (the `inv` field). Because the proof is a structure field, every
  inhabitant of `CardSpec` is by construction a valid
  operator-relation pair — the (op, rel) pair cannot be bundled
  without the op-local cardinality witness.

  The loose-argument theorem `Card_relation_lift` from `Raw.Card`
  remains available for cases where the pieces are produced or
  consumed separately; `CardSpec.replace` below is the pipeline-level
  lift specialised for the bundled form. -/

structure CardSpec (InputKind : DataKind) (Out : Type) where
  op : Pipeline InputKind.toType Out
  outCard : Out → Nat
  rel : Nat → Nat → Prop
  inv : ∀ d : InputKind.toType,
    rel (InputKind.size d) (outCard (runPipeline op d))

/-- Pipeline-level cardinality relation for a `CardSpec`. The bundle's
    op-local `inv` field is lifted through `Card_relation_lift` once, so
    every operator presented as a `CardSpec` inherits the
    pipeline-level law uniformly. -/
theorem CardSpec.replace
    {PreInput : Type} {InputKind : DataKind} {Out : Type}
    (spec : CardSpec InputKind Out)
    (pre : Pipeline PreInput InputKind.toType) (input : PreInput) :
    spec.rel
      (InputKind.size (runPipeline pre input))
      (spec.outCard (runPipeline (pre +++ spec.op) input)) :=
  Card_relation_lift spec.op spec.outCard spec.rel spec.inv pre input

end LeanDBProof.PropertySkeleton.Bundle
