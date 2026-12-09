import LeanDBProof.Basic
import LeanDBProof.Lemma.ListUtil
import Mathlib.Data.List.Perm.Subperm

namespace LeanDBProof

theorem distinct_output_subperm_after_prefix
    {RowSchema : Schema} [DecidableEq (Row RowSchema)]
    (input : Database RowSchema)
    (pref : Pipeline (Database RowSchema) (Database RowSchema)) :
    (let D := runPipeline pref input
     (runDFOp (DFOp.distinct : DFOp (.flat RowSchema) (.flat RowSchema)) D).Subperm D) := by
  dsimp [runDFOp]
  exact List.subperm_of_subset (nodup_eraseDups (runPipeline pref input))
    (by
      intro r hr
      exact (List.mem_eraseDups.mp hr))

end LeanDBProof
