import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

/-- Project a row over an appended schema back to the left/input schema. -/
def Row.projectLeft : {S T : Schema} → Row (S ⊕ T) → Row S
  | [], _, _ => ()
  | _ :: _, _, (cell, rest) => (cell, Row.projectLeft rest)

/-- Projecting the left part of an appended row recovers the original row. -/
theorem Row.projectLeft_append (S T : Schema) (r : Row S) (t : Row T) :
    Row.projectLeft (Row.append S T r t) = r := by
  induction S with
  | nil =>
      cases r
      rfl
  | cons c rest ih =>
      rcases r with ⟨cell, rowRest⟩
      simp [Row.append, Row.projectLeft, ih]

/-- The bundled subsumption/bag law for `withColumn` in its add-column branch. -/
def withColumnProjectSpec {S : Schema} (name : ColName) {β : Type}
    (e : Expr (Row S) β) :
    SubsumpSpec (.flat S) (Database (S ⊕ [{ name := name, type := β }])) where
  op := Pipeline.consOp (DFOp.withColumnAdd name e) Pipeline.nil
  rel := fun input output => List.Perm (List.map Row.projectLeft output) input
  inv := by
    intro d
    simp only [runPipeline, runDFOp, List.map_map]
    induction d with
    | nil =>
        simp
    | cons row rows ih =>
        simp only [List.map_cons, Function.comp_apply]
        rw [Row.projectLeft_append]
        exact List.Perm.cons row ih

/-- After any prefix, `withColumn` preserves the input rows as a multiset once the
new column is projected away. -/
theorem withColumn_project_bag {S : Schema} (name : ColName) {β : Type}
    (e : Expr (Row S) β) {PreInput : Type}
    (pre : Pipeline PreInput (Database S)) (input : PreInput) :
    List.Perm
      (List.map Row.projectLeft
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.withColumnAdd name e) Pipeline.nil)
          input))
      (runPipeline pre input) := by
  exact (withColumnProjectSpec name e).replace pre input

end LeanDBProof
