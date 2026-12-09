import LeanDBProof.Basic
import LeanDBProof.Lemma

namespace LeanDBProof.PropertySkeleton.Raw
open LeanDBProof

/-! # Card: Operator-Parameterized Cardinality Relations (Raw form)

  An op-local cardinality relation `rel (InputKind.size d)
  (outCard (runPipeline op d))` between every input's row count and
  the cardinality of the op's output lifts compositionally: appending
  `op` to any upstream pipeline `pre` preserves the relation between
  the cardinality of `pre`'s output and the final cardinality.

  `rel : Nat → Nat → Prop` sees only the two cardinalities — the
  paper's `CardRel(|D|, |execute(D, op)|)` form. The two op-side
  parameters generalise over everything that can end a workload:

  - `op : Pipeline InputKind.toType Out` — the appended suffix. A
    single DFOp is `.consOp dfOp .nil`, a single Action is
    `.consAction action .nil`, and multi-step suffixes come for free.
  - `outCard : Out → Nat` — how to read a cardinality off the
    suffix's output: `OutputKind.size` for a DFOp suffix,
    `List.length` for a data-returning Action (`take`/`collect`),
    `id` for `Action.count` (its output already is the cardinality).

  The op-local proof obligation `cardinalityInvariant` carries the
  algebraic content (usually a one-liner from a `List.length_*`
  lemma); `Card_relation_lift` is the Pipeline-plumbing that lifts it
  into any host pipeline. See `docs/Card.md` for the running example
  (`DFOp.filter` bounded by `List.length_filter_le`). -/

/-- **Card framework theorem.** If the op-local cardinality relation
    `rel (InputKind.size d) (outCard (runPipeline op d))` holds for
    every input `d`, then the same relation holds between the
    cardinality of the data produced by any upstream pipeline `pre`
    and the output cardinality after appending `op`. -/
theorem Card_relation_lift
    {PreInput : Type} {InputKind : DataKind} {Out : Type}
    (op : Pipeline InputKind.toType Out)
    (outCard : Out → Nat)
    (rel : Nat → Nat → Prop)
    (cardinalityInvariant : ∀ d : InputKind.toType,
       rel (InputKind.size d) (outCard (runPipeline op d)))
    (pre : Pipeline PreInput InputKind.toType) (input : PreInput) :
    rel
      (InputKind.size (runPipeline pre input))
      (outCard (runPipeline (pre +++ op) input)) := by
  rw [runPipeline_append]
  exact cardinalityInvariant (runPipeline pre input)

end LeanDBProof.PropertySkeleton.Raw
