import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

theorem filter_runDFOp_subperm
    {RowSchema : Schema}
    (db : Database RowSchema)
    (pred : Expr (Row RowSchema) Bool) :
    (runDFOp (DFOp.filter pred) db).Subperm db := by
  change (List.filter (fun row => (runExpr pred row).getD false) db).Subperm db
  exact List.Sublist.subperm List.filter_sublist

theorem filter_output_subperm_after_prefix
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema))
    (input : In)
    (pred : Expr (Row RowSchema) Bool) :
    (runDFOp (DFOp.filter pred) (runPipeline pref input)).Subperm
      (runPipeline pref input) := by
  exact filter_runDFOp_subperm (runPipeline pref input) pred

theorem filter_suffix_output_subperm_after_prefix
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema))
    (input : In)
    (pred : Expr (Row RowSchema) Bool) :
    (runPipeline
        (pref +++ Pipeline.consOp (DFOp.filter pred) Pipeline.nil)
        input).Subperm (runPipeline pref input) := by
  rw [runPipeline_append]
  exact filter_output_subperm_after_prefix Pipeline.nil
    (runPipeline pref input) pred

end LeanDBProof
