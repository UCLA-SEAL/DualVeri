import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

private theorem List.filterMap_head?_subperm_flatMap {α β : Type}
    (l : List β) (f : β → List α) :
    (l.filterMap (fun x => (f x).head?)).Subperm (l.flatMap f) := by
  apply List.Sublist.subperm
  induction l with
  | nil =>
      simp
  | cons x xs ih =>
      cases hfx : f x with
      | nil =>
          simpa [hfx] using ih
      | cons a as =>
          have htail :
              (xs.filterMap (fun x => (f x).head?)).Sublist
                (as ++ xs.flatMap f) := by
            exact ih.trans (List.sublist_append_right as (xs.flatMap f))
          simpa [hfx] using List.Sublist.cons_cons a htail

theorem dropDuplicates_output_subperm_after_prefix
    {In : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    (runDFOp (DFOp.dropDuplicates key) (runPipeline pref input)).Subperm
      (runPipeline pref input) := by
  let D : Database RowSchema := runPipeline pref input
  change (runDFOp (DFOp.dropDuplicates key) D).Subperm D
  let keyFun : Row RowSchema → Row KeySchema :=
    fun row => (runExpr key row).getD (Row.allNull KeySchema)
  change ((Database.groupBy keyFun D).filterMap
      (fun x => x.subDB.head?)).Subperm D
  exact (List.filterMap_head?_subperm_flatMap
      (Database.groupBy keyFun D) (fun x => x.subDB)).trans
    (Database.groupBy_perm keyFun D).subperm

theorem dropDuplicates_appended_prefix_subperm
    {In : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    (runPipeline
      (pref +++ Pipeline.consOp (DFOp.dropDuplicates key) Pipeline.nil)
      input).Subperm (runPipeline pref input) := by
  rw [runPipeline_append]
  simpa [runPipeline] using
    (dropDuplicates_output_subperm_after_prefix
      (Pipeline.nil : Pipeline (Database RowSchema) (Database RowSchema))
      (runPipeline pref input) key)

end LeanDBProof
