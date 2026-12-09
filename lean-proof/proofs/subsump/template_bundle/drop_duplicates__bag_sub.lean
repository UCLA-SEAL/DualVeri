import LeanDBProof.PropertySkeleton.Bundle.Subsump
import LeanDBProof.Lemma.GroupBy
import Mathlib.Data.List.Perm.Subperm

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

private theorem filterMap_head_sublist_flatten {α : Type u} :
    ∀ xs : List (List α), (xs.filterMap List.head?).Sublist xs.flatten
  | [] => by
      simp
  | [] :: xs => by
      simpa using filterMap_head_sublist_flatten xs
  | (a :: ys) :: xs => by
      have htail :
          (xs.filterMap List.head?).Sublist (ys ++ xs.flatten) :=
        List.sublist_append_of_sublist_right
          (filterMap_head_sublist_flatten xs)
      exact List.Sublist.cons_cons a htail

private theorem filterMap_head_subperm_flatten {α : Type u}
    (xs : List (List α)) :
    (xs.filterMap List.head?).Subperm xs.flatten := by
  exact (filterMap_head_sublist_flatten xs).subperm

private theorem dropDuplicates_subperm {S K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row S) (Row K)) (d : Database S) :
    (runDFOp (DFOp.dropDuplicates key) d).Subperm d := by
  unfold runDFOp
  let keyFun : Row S → Row K :=
    fun row => (runExpr key row).getD (Row.allNull K)
  let groups := Database.groupBy keyFun d
  have hheads :
      (List.filterMap (fun x => List.head? x.subDB) groups).Subperm
        (groups.flatMap (·.subDB)) := by
    simpa [List.filterMap_map, List.flatMap, List.flatten]
      using filterMap_head_subperm_flatten (groups.map (fun x => x.subDB))
  have hgroups : (groups.flatMap (·.subDB)).Subperm d := by
    exact (Database.groupBy_perm keyFun d).subperm
  exact hheads.trans hgroups

def dropDuplicatesSubsumpSpec {S K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row S) (Row K)) :
    SubsumpSpec (.flat S) (Database S) where
  op := .consOp (DFOp.dropDuplicates key) .nil
  rel := fun d out => out.Subperm d
  inv := by
    intro d
    exact dropDuplicates_subperm key d

theorem dropDuplicates_pipeline_subperm {PreInput : Type} {S K : Schema}
    [DecidableEq (Row K)] (key : Expr (Row S) (Row K))
    (pre : Pipeline PreInput (Database S)) (input : PreInput) :
    (runPipeline (pre +++ (Pipeline.consOp (DFOp.dropDuplicates key) .nil))
        input).Subperm
      (runPipeline pre input) := by
  exact (dropDuplicatesSubsumpSpec key).replace pre input

end LeanDBProof
