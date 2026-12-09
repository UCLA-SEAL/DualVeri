import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

namespace Row

/-- Project a row over an appended schema back to its left, original schema. -/
def projectLeft : (S T : Schema) → Row (S ⊕ T) → Row S
  | [], _, _ => ()
  | _ :: rest, T, (cell, tail) => (cell, projectLeft rest T tail)

@[simp]
theorem projectLeft_append (S T : Schema) (left : Row S) (right : Row T) :
    projectLeft S T (Row.append S T left right) = left := by
  induction S with
  | nil =>
      cases left
      rfl
  | cons c rest ih =>
      cases left with
      | mk cell tail =>
          simp [projectLeft, Row.append, ih]

@[simp]
theorem map_projectLeft_append (S T : Schema) (makeRight : Row S → Row T)
    (db : Database S) :
    List.map (projectLeft S T)
        (List.map (fun row => Row.append S T row (makeRight row)) db) = db := by
  induction db with
  | nil => rfl
  | cons row rows ih =>
      simp [ih]

end Row

theorem with_columns_execute_projectLeft_perm
    {In : Type} {RowSchema : Schema} (pref : Pipeline In (Database RowSchema))
    (input : In) (name : ColName) {β : Type} (e : Expr (Row RowSchema) β) :
    List.Perm
      (List.map (Row.projectLeft RowSchema [{ name := name, type := β }])
        (runDFOp (DFOp.withColumnAdd name e) (runPipeline pref input)))
      (runPipeline pref input) := by
  apply List.Perm.of_eq
  simpa [runDFOp] using
    Row.map_projectLeft_append RowSchema [{ name := name, type := β }]
      (fun row => (runExpr e row, ())) (runPipeline pref input)

theorem with_columns_prefix_projectLeft_perm
    {In : Type} {RowSchema : Schema} (pref : Pipeline In (Database RowSchema))
    (input : In) (name : ColName) {β : Type} (e : Expr (Row RowSchema) β) :
    List.Perm
      (List.map (Row.projectLeft RowSchema [{ name := name, type := β }])
        (runPipeline
          (pref +++ Pipeline.consOp (DFOp.withColumnAdd name e) Pipeline.nil)
          input))
      (runPipeline pref input) := by
  simpa [runPipeline_append, runPipeline] using
    with_columns_execute_projectLeft_perm pref input name e

end LeanDBProof
