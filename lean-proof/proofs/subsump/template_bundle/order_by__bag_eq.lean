import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

noncomputable def orderByPermSpec
    (RowSchema : Schema) (keys : List (SortKey RowSchema)) :
    SubsumpSpec (.flat RowSchema) (Database RowSchema) where
  op := .consOp (DFOp.orderBy keys) .nil
  rel := fun d out => d.Perm out
  inv := by
    intro d
    change d.Perm
      (List.mergeSort d
        (fun r1 r2 => SortKey.lexCompare keys r1 r2 != Ordering.gt))
    exact (List.mergeSort_perm d
      (fun r1 r2 => SortKey.lexCompare keys r1 r2 != Ordering.gt)).symm

theorem orderBy_pipeline_perm
    {PreInput : Type} {RowSchema : Schema}
    (keys : List (SortKey RowSchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (runPipeline pre input).Perm
      (runPipeline (pre +++ (.consOp (DFOp.orderBy keys) .nil)) input) := by
  exact (orderByPermSpec RowSchema keys).replace pre input
