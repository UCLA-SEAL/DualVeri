import LeanDBProof.Basic
import LeanDBProof.Lemma

namespace LeanDBProof.PropertySkeleton.Raw
open LeanDBProof

/-! # Subsump: Operator-Parameterized Bag Relations (Raw form)

  An op-local bag relation `rel d (runPipeline op d)` between every
  input `d` and the op's output data lifts compositionally: appending
  `op` to any upstream pipeline `pre` preserves the relation between
  `pre`'s output data and the data produced after running `op`.

  Where Card constrains *how many* output rows there are, Subsump
  constrains *which elements* end up in the output — an element-level
  fact rather than a size-level one. The output side of `rel` is the
  full output value `Out`, not its cardinality, so unlike Card no
  `outCard` reader is needed.

  The two op-side parameters mirror Card's:

  - `op : Pipeline InputKind.toType Out` — the appended suffix. A
    single DFOp is `.consOp dfOp .nil`, a single Action is
    `.consAction action .nil`, and multi-step suffixes come for free.
  - `rel : InputKind.toType → Out → Prop` — the element-level relation
    between input data and the suffix's output.

  The op-local proof obligation `bagInvariant` carries the algebraic
  content (usually a one-liner from a `List.mem_*` / `List.Perm`
  lemma); `Subsump_bag` is the Pipeline-plumbing that lifts it into any
  host pipeline. See `docs/Subsump.md` for the running example
  (`DFOp.filter e` with the membership relation
  `fun I O => ∀ x ∈ I, runExpr e x = true → x ∈ O`, discharged by
  `List.mem_filter`). -/

/-- **Subsump framework theorem.** If the op-local bag relation
    `rel d (runPipeline op d)` holds for every input `d`, then the same
    relation holds between the data produced by any upstream pipeline
    `pre` and the data produced after appending `op`. -/
theorem Subsump_bag
    {PreInput : Type} {InputKind : DataKind} {Out : Type}
    (op : Pipeline InputKind.toType Out)
    (rel : InputKind.toType → Out → Prop)
    (bagInvariant : ∀ d : InputKind.toType, rel d (runPipeline op d))
    (pre : Pipeline PreInput InputKind.toType) (input : PreInput) :
    rel
      (runPipeline pre input)
      (runPipeline (pre +++ op) input) := by
  rw [runPipeline_append]
  exact bagInvariant (runPipeline pre input)

end LeanDBProof.PropertySkeleton.Raw
