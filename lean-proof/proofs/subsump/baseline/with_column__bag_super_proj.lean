import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- Projection from a row over an appended schema back to the left schema. -/
def Row.projectLeft : (S₁ S₂ : Schema) → Row (S₁ ⊕ S₂) → Row S₁
  | [], _S₂, _row => ()
  | _col :: rest, S₂, (cell, tail) =>
      (cell, Row.projectLeft rest S₂ tail)

@[simp]
theorem Row.projectLeft_append
    (S₁ S₂ : Schema) (left : Row S₁) (right : Row S₂) :
    Row.projectLeft S₁ S₂ (Row.append S₁ S₂ left right) = left := by
  induction S₁ with
  | nil =>
      cases left
      rfl
  | cons col rest ih =>
      rcases left with ⟨cell, tail⟩
      simp [Row.projectLeft, Row.append, ih]

/-- After any workload prefix, running `withColumn` in its add-column branch
    preserves exactly the input rows as a bag once the newly added column is
    projected away. -/
theorem withColumnAdd_pipeline_projectLeft_perm
    {In : Type} {S : Schema}
    (pref : Pipeline In (Database S)) (input : In)
    (name : ColName) {β : Type} (e : Expr (Row S) β) :
    List.Perm
      (List.map (Row.projectLeft S [{ name := name, type := β }])
        (runPipeline
          (pref +++ Pipeline.consOp
            (DFOp.withColumnAdd (RowSchema := S) name e)
            Pipeline.nil)
          input))
      (runPipeline pref input) := by
  rw [runPipeline_append]
  simp [runPipeline, runDFOp, List.map_map, Function.comp_def]

end LeanDBProof
