import LeanDBProof.Lemma.Pipeline

open LeanDBProof

theorem orderBy_preserves_rows_as_bag_after_prefix
    {In : Type} {RowSchema : Schema}
    (pre : Pipeline In (Database RowSchema)) (input : In)
    (keys : List (SortKey RowSchema)) :
    List.Perm (runPipeline pre input)
      (runPipeline
        (pre +++ Pipeline.consOp (DFOp.orderBy keys) Pipeline.nil) input) := by
  rw [runPipeline_append]
  dsimp [runPipeline]
  exact (List.mergeSort_perm (runPipeline pre input)
    (fun r1 r2 => SortKey.lexCompare keys r1 r2 != Ordering.gt)).symm
