import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

noncomputable section

abbrev AggSchema : Schema :=
  [{ name := "kurtosis", type := Rat }]

abbrev RecombineSchema : Schema :=
  [ { name := "values", type := List Rat }
  , { name := "count", type := Nat }
  , { name := "hasValue", type := Bool }]

def kurtosis {RowSchema : Schema} : Expr (Database RowSchema) (Row AggSchema) :=
  Expr.when
    (Expr.eq Expr.countAll (Expr.lit 0))
    Expr.null
    (Expr.lit (some (-2 : Rat), ()))

def kurtosisRef (KeySchema : Schema) :
    ColumnRef (KeySchema ⊕ AggSchema) "kurtosis" Rat :=
  ColumnRef.appendRight KeySchema
    (ColumnRef.head (name := "kurtosis") (α := Rat) (rest := []))

def compact_list (KeySchema : Schema)
    (db : Database (KeySchema ⊕ AggSchema)) : Row RecombineSchema :=
  let values : List Rat := db.filterMap fun row =>
    Row.getCol (kurtosisRef KeySchema) row
  (some values, (some values.length, (some (decide (0 < values.length)), ())))

def compactHasValue (combined : Row RecombineSchema) : Bool :=
  match combined with
  | (_, (_, (some b, ()))) => b
  | _ => false

def nonempty_implies_defined_geq_neg2
    (global : Option (Row AggSchema)) (combined : Row RecombineSchema) : Prop :=
  compactHasValue combined = true →
    ∃ v : Rat, global = some (some v, ()) ∧ (-2 : Rat) ≤ v

set_option linter.flexible false in
theorem kurtosis_compact_list_nonempty_implies_defined_geq_neg2
    {InputSchema RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline (Database InputSchema) (Database RowSchema))
    (input : Database InputSchema)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    nonempty_implies_defined_geq_neg2
      (runExpr (kurtosis (RowSchema := RowSchema)) (runPipeline pre input))
      (compact_list KeySchema
        (runPipeline
          (pre +++
            Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp (DFOp.agg (kurtosis (RowSchema := RowSchema)))
                Pipeline.nil))
          input)) := by
  rw [runPipeline_append]
  unfold nonempty_implies_defined_geq_neg2
  by_cases h : (runPipeline pre input).length = 0
  · have hnil : runPipeline pre input = [] := List.eq_nil_of_length_eq_zero h
    simp [compactHasValue, compact_list, runPipeline, runDFOp, Database.groupBy,
      hnil]
  · intro _
    have hglobal :
        runExpr (kurtosis (RowSchema := RowSchema)) (runPipeline pre input) =
          some (some (-2 : Rat), ()) := by
      unfold kurtosis
      simp [runExpr, h]
      rfl
    exact ⟨-2, hglobal, le_refl (-2 : Rat)⟩

end

end LeanDBProof
