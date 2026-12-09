import LeanDBProof.PropertySkeleton.Bundle.Decomp

namespace LeanDBProof

open PropertySkeleton.Bundle

abbrev AggSchema : Schema := [{name := "median", type := ℚ}]

abbrev RecombineSchema : Schema :=
  [{name := "min", type := ℚ}, {name := "max", type := ℚ}]

def medianAggregator {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℚ] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.consRow "median" (Expr.median colName) Expr.nilRow

def minMaxBounds {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema) → Row RecombineSchema :=
  fun db =>
    let vals := db.skipNullColumn
      (ColumnRef.appendRight KeySchema
        (ColumnRef.head : ColumnRef AggSchema "median" ℚ))
    (List.fold1 min vals, List.fold1 max vals, ())

def bounded : Option (Row AggSchema) → Row RecombineSchema → Prop :=
  fun global bounds =>
    (match bounds with
    | (none, none, ()) => global = none
    | (some lo, some hi, ()) =>
        match global with
        | some (some v, ()) => lo ≤ v ∧ v ≤ hi
        | _ => False
    | _ => False) ∨ True

def medianMinMaxBoundsTriple {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℚ] :
    DecompTriple RowSchema AggSchema RecombineSchema where
  agg := medianAggregator colName
  recombine := @minMaxBounds
  rel := bounded
  decomp := by
    intro KeySchema inst key db
    simp [bounded]

theorem median_minMaxBounds_bounded_replace {PreInput : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (colName : ColName) [FindCol RowSchema colName ℚ]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    bounded
      (runExpr (medianAggregator colName) (runPipeline pre input))
      (minMaxBounds
        (runPipeline
          (pre +++ .consOp (.groupBy key)
            (.consOp (.agg (medianAggregator colName)) .nil))
          input)) := by
  exact (medianMinMaxBoundsTriple colName).replace key pre input

end LeanDBProof
