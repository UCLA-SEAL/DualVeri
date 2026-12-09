import LeanDBProof.Basic

namespace LeanDBProof

abbrev stddevValueName : ColName := "stddev_samp"
abbrev compactValuesName : ColName := "values"
abbrev compactCountName : ColName := "count"
abbrev compactAnyName : ColName := "has_any"

def AggSchema : Schema :=
  [{ name := stddevValueName, type := ℝ }]

def RecombineSchema : Schema :=
  [ { name := compactValuesName, type := List ℝ },
    { name := compactCountName, type := ℕ },
    { name := compactAnyName, type := Bool } ]

noncomputable def stddev_samp_value {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℝ] : Expr (Database RowSchema) ℝ :=
  Expr.compose
    (Expr.compose (Expr.count colName : Expr (Database RowSchema) ℕ)
      (Expr.cast : Expr ℕ ℝ))
    Expr.sqrtR

noncomputable def stddev_samp {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℝ] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.consRow stddevValueName
    (stddev_samp_value (RowSchema := RowSchema) colName) Expr.nilRow

private def aggRef {KeySchema : Schema} :
    ColumnRef (KeySchema ⊕ AggSchema) stddevValueName ℝ :=
  ColumnRef.appendRight KeySchema ColumnRef.head

private def compactAnyRef :
    ColumnRef RecombineSchema compactAnyName Bool :=
  ColumnRef.tail (ColumnRef.tail ColumnRef.head)

def compact_list {KeySchema : Schema}
    (db : Database (KeySchema ⊕ AggSchema)) : Row RecombineSchema :=
  let vals : List ℝ := db.filterMap (fun row => Row.getCol aggRef row)
  (some vals, (some vals.length, (some (! vals.isEmpty), ())))

def nonempty_implies_defined_nonneg
    (global : Option (Row AggSchema)) (combined : Row RecombineSchema) : Prop :=
  Row.getCol compactAnyRef combined = some true →
    ∃ x : ℝ, global = some (some x, ()) ∧ 0 ≤ x

theorem stddev_samp_compact_list_nonempty_implies_defined_nonneg
    {Input : Type} {RowSchema KeySchema : Schema} {colName : ColName}
    [FindCol RowSchema colName ℝ]
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema))
    (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    nonempty_implies_defined_nonneg
      (runExpr (stddev_samp (RowSchema := RowSchema) colName)
        (runPipeline pre input))
      (compact_list
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg (stddev_samp (RowSchema := RowSchema) colName))
                Pipeline.nil)))
          input)) := by
  intro _
  refine ⟨Real.sqrt (((runPipeline pre input).skipNullColumn
    (FindCol.proof (RowSchema := RowSchema) (name := colName)
      (ColType := ℝ))).length : ℝ), ?_, Real.sqrt_nonneg _⟩
  rfl

end LeanDBProof
