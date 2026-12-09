import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

theorem offset_suffix_output_subperm_prefix_result
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema)) (input : In) (n : Nat) :
    (runPipeline
      (pref +++
        Pipeline.consOp (DFOp.offset (RowSchema := RowSchema) n) Pipeline.nil)
      input).Subperm (runPipeline pref input) := by
  rw [runPipeline_append]
  change (List.drop n (runPipeline pref input)).Subperm
    (runPipeline pref input)
  exact (List.drop_sublist n (runPipeline pref input)).subperm

end LeanDBProof
