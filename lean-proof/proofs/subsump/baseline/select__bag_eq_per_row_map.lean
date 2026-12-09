import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

theorem select_prefix_filterMap_perm
    {In : Type} {RowSchema RowSchema' : Schema}
    (pre : Pipeline In (Database RowSchema))
    (input : In)
    (project : Expr (Row RowSchema) (Row RowSchema')) :
    List.Perm
      (runPipeline
        (pre +++ Pipeline.consOp (DFOp.select project) Pipeline.nil)
        input)
      (List.filterMap (runExpr project) (runPipeline pre input)) := by
  rw [runPipeline_append]
  simp [runPipeline, runDFOp]

end LeanDBProof
