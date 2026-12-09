import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- The bag relation requested for `dropna`: every output row is drawn from the
input bag with multiplicity no larger than in the input bag. -/
def DropnaBagRel {S : Schema} (input output : Database S) : Prop :=
  output.Subperm input

/-- After any workload prefix, `dropna` can only discard rows: the output bag is
subpermuted by the input bag produced by the prefix. -/
theorem dropna_bagRel_after_prefix
    {In : Type} {S : Schema}
    (pref : Pipeline In (Database S))
    (input : In)
    (subsetChecks : List (Expr (Row S) Bool))
    (threshold : ℕ) :
    let D : Database S := runPipeline pref input
    DropnaBagRel D (runDFOp (DFOp.dropna subsetChecks threshold) D) := by
  intro D
  unfold DropnaBagRel
  change (List.filter
      (fun row : Row S =>
        decide
          (threshold ≤
            List.countP
              (fun check : Expr (Row S) Bool =>
                (runExpr check row).getD false)
              subsetChecks))
      D).Subperm D
  exact List.Sublist.subperm List.filter_sublist

/-- The same fact stated as running the prefix followed by the genuine `dropna`
operator as a one-operator suffix. -/
theorem dropna_suffix_output_subperm_prefix_output
    {In : Type} {S : Schema}
    (pref : Pipeline In (Database S))
    (input : In)
    (subsetChecks : List (Expr (Row S) Bool))
    (threshold : ℕ) :
    (runPipeline
        (pref +++ Pipeline.consOp
          (DFOp.dropna subsetChecks threshold) Pipeline.nil)
        input).Subperm (runPipeline pref input) := by
  rw [runPipeline_append]
  simpa [DropnaBagRel]
    using dropna_bagRel_after_prefix
      (Pipeline.nil : Pipeline (Database S) (Database S))
      (runPipeline pref input) subsetChecks threshold

end LeanDBProof
