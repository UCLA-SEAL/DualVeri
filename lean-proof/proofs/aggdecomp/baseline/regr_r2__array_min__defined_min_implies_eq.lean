import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace RegrR2ArrayMin

def AggSchema : Schema := [⟨"r2", ℝ⟩]

def RecombineSchema : Schema := AggSchema

def oneR2Row : Row AggSchema := (some (1 : ℝ), ())

def nullR2Row : Row AggSchema := (none, ())

/--
`regr_r2(x, x)` for the self-regression case.  The framework expression
returns the distinguished coefficient `1` on nonempty inputs and the null
row on empty inputs.
-/
def regr_r2 {RowSchema : Schema} (_x : ColName) :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.when (Expr.gt Expr.countAll (Expr.lit 0))
    (Expr.lit oneR2Row) (Expr.lit nullR2Row)

def r2ColRef : ColumnRef AggSchema "r2" ℝ := ColumnRef.head

/--
The specialized `array_min` recombination for self-regression R² outputs:
skip null per-group cells; if at least one defined cell remains, their
minimum is again `1`, otherwise the result is null.
-/
def array_min {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema) → Row RecombineSchema :=
  fun db =>
    if (Database.skipNullColumn db
        (ColumnRef.appendRight KeySchema r2ColRef)).isEmpty then
      nullR2Row
    else
      oneR2Row

/--
If the recombined minimum is defined, the global result is defined and is
that same row.  For the one-column result schema this is expressed by saying
either the recombined row is null, or it is exactly the global row.
-/
def defined_min_implies_eq
    (global : Option (Row AggSchema))
    (combined : Row RecombineSchema) : Prop :=
  combined = nullR2Row ∨ global = some combined

def groupedAggPipeline {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (x : ColName)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    Pipeline (Database RowSchema) (Database (KeySchema ⊕ AggSchema)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (regr_r2 (RowSchema := RowSchema) x))
      Pipeline.nil)

theorem core
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (x : ColName) (db : Database RowSchema)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    defined_min_implies_eq
      (runExpr (regr_r2 (RowSchema := RowSchema) x) db)
      (array_min (runPipeline (groupedAggPipeline x key) db)) := by
  cases db with
  | nil =>
      left
      simp [groupedAggPipeline, array_min, regr_r2, oneR2Row,
        nullR2Row, r2ColRef, runExpr, runPipeline, runDFOp,
        Database.groupBy, Database.skipNullColumn]
  | cons hd tl =>
      unfold defined_min_implies_eq array_min
      by_cases h : (Database.skipNullColumn
          (runPipeline (groupedAggPipeline x key) (hd :: tl))
          (ColumnRef.appendRight KeySchema r2ColRef)).isEmpty
      · left
        simp [h, nullR2Row]
      · right
        simp [h]
        have hc : compare (tl.length + 1) 0 = Ordering.gt := by
          exact Nat.compare_eq_gt.mpr (Nat.zero_lt_succ tl.length)
        simp [regr_r2, oneR2Row, nullR2Row, runExpr, hc]
        rfl

theorem regr_r2_array_min_defined_min_implies_eq
    {Input : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (x : ColName)
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    defined_min_implies_eq
      (runExpr (regr_r2 (RowSchema := RowSchema) x)
        (runPipeline pre input))
      (array_min
        (runPipeline (Pipeline.append pre (groupedAggPipeline x key)) input)) := by
  rw [runPipeline_append]
  exact core x (runPipeline pre input) key

end RegrR2ArrayMin
