import LeanDBProof.Basic

open LeanDBProof

namespace LeanDBProof

/-- After any workload prefix, `limit n` returns a sub-multiset of the rows
produced by that prefix.  Equivalently, every output row of the limit operator
occurs among the input rows, with multiplicity no greater than in the input. -/
theorem limit_subperm_after_prefix {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema)) (input : In) (n : Nat) :
    (runDFOp (DFOp.limit n) (runPipeline pref input)).Subperm
      (runPipeline pref input) := by
  simpa [runDFOp] using
    (List.take_sublist n (runPipeline pref input)).subperm

end LeanDBProof
