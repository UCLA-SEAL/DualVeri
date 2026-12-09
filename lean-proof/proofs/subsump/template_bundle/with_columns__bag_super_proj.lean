import LeanDBProof.PropertySkeleton.Bundle.Subsump
import Mathlib.Data.List.Perm.Basic

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

def Row.projectLeft : {S T : Schema} → Row (S ⊕ T) → Row S
  | [], _, _ => ()
  | _ :: _, _, (v, rest) => (v, Row.projectLeft rest)

@[simp] theorem Row.projectLeft_append {S T : Schema}
    (r : Row S) (extra : Row T) :
    Row.projectLeft (S := S) (T := T) (Row.append S T r extra) = r := by
  induction S with
  | nil => cases r; rfl
  | cons _ S ih =>
      cases r with
      | mk v tail =>
          simp [Row.projectLeft, Row.append, ih]

noncomputable def withColumnsAddSpec {S : Schema} (name : ColName) {β : Type}
    (e : Expr (Row S) β) :
    SubsumpSpec (.flat S) (Database (S ⊕ [{ name := name, type := β }])) where
  op := .consOp (DFOp.withColumnAdd name e) .nil
  rel := fun input output =>
    (output.map (fun r =>
      Row.projectLeft (S := S) (T := [{ name := name, type := β }]) r)).Perm input
  inv := by
    intro d
    simp [runPipeline, runDFOp, List.map_map, Function.comp_def]

theorem with_columns_project_back_perm {PreInput : Type} {S : Schema}
    (name : ColName) {β : Type} (e : Expr (Row S) β)
    (pre : Pipeline PreInput (Database S)) (input : PreInput) :
    ((runPipeline (pre +++ (withColumnsAddSpec name e).op) input).map
        (fun r =>
          Row.projectLeft (S := S) (T := [{ name := name, type := β }]) r)).Perm
      (runPipeline pre input) := by
  exact (withColumnsAddSpec name e).replace pre input

end LeanDBProof
