import LeanDBProof.PropertySkeleton.Bundle.Decomp

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace StddevSampCompactList

def stddevCol : ColName := "stddev_samp"
def valuesCol : ColName := "compact_values"
def countCol : ColName := "compact_count"
def hasAnyCol : ColName := "compact_has_any"

def AggSchema : Schema := [⟨stddevCol, ℝ⟩]

def RecombineSchema : Schema :=
  [⟨valuesCol, List ℝ⟩, ⟨countCol, ℕ⟩, ⟨hasAnyCol, Bool⟩]

noncomputable def aggregator (RowSchema : Schema) (colName : ColName)
    [FindCol RowSchema colName ℝ] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.consRow stddevCol
    (Expr.compose (Expr.compose (Expr.count colName) Expr.cast) Expr.sqrtR)
    Expr.nilRow

def aggRef (KeySchema : Schema) :
    ColumnRef (KeySchema ⊕ AggSchema) stddevCol ℝ :=
  ColumnRef.appendRight KeySchema (ColumnRef.head (rest := []))

def aggValue {KeySchema : Schema} (r : Row (KeySchema ⊕ AggSchema)) : Option ℝ :=
  Row.getCol (aggRef KeySchema) r

def compactList {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema) → Row RecombineSchema := fun db =>
  let vals := db.filterMap aggValue
  (some vals, (some vals.length, (some (!vals.isEmpty), ())))

def nonempty_implies_defined_nonneg :
    Option (Row AggSchema) → Row RecombineSchema → Prop
  | some (some v, ()), (some _vals, (some _n, (some hasAny, ()))) =>
      hasAny = true → 0 ≤ v
  | none, (some _vals, (some _n, (some hasAny, ()))) => hasAny = false
  | some (none, ()), (some _vals, (some _n, (some hasAny, ()))) =>
      hasAny = false
  | _, _ => False

lemma aggregator_eval (RowSchema : Schema) (colName : ColName)
    [FindCol RowSchema colName ℝ] (db : Database RowSchema) :
    ∃ v, runExpr (aggregator RowSchema colName) db = some (some v, ()) ∧
      0 ≤ v := by
  refine ⟨√(((db.skipNullColumn (FindCol.proof (RowSchema := RowSchema)
    (name := colName) (ColType := ℝ))).length : ℝ)), ?_, Real.sqrt_nonneg _⟩
  rfl

lemma triple_decomp (RowSchema : Schema) (colName : ColName)
    [FindCol RowSchema colName ℝ] :
    ∀ {KeySchema : Schema} [DecidableEq (Row KeySchema)]
      (key : Row RowSchema → Row KeySchema) (db : Database RowSchema),
      nonempty_implies_defined_nonneg
        (runExpr (aggregator RowSchema colName) db)
        (compactList
          (List.filterMap
            (fun pair =>
              Option.map
                (fun aggRow => Row.append KeySchema AggSchema pair.key aggRow)
                (runExpr (aggregator RowSchema colName) pair.subDB))
            (Database.groupBy key db))) := by
  intro KeySchema inst key db
  rcases aggregator_eval RowSchema colName db with ⟨v, hv, hv_nonneg⟩
  rw [hv]
  intro _
  exact hv_nonneg

noncomputable def stddevSampCompactListTriple (RowSchema : Schema)
    (colName : ColName) [FindCol RowSchema colName ℝ] :
    DecompTriple RowSchema AggSchema RecombineSchema where
  agg := aggregator RowSchema colName
  recombine := @compactList
  rel := nonempty_implies_defined_nonneg
  decomp := triple_decomp RowSchema colName

theorem stddev_samp_compact_list_nonempty_implies_defined_nonneg
    {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (colName : ColName)
    [FindCol RowSchema colName ℝ]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    nonempty_implies_defined_nonneg
      (runExpr (aggregator RowSchema colName) (runPipeline pre input))
      (compactList
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp (DFOp.agg (aggregator RowSchema colName))
              Pipeline.nil))
          input)) := by
  exact (stddevSampCompactListTriple RowSchema colName).replace key pre input

end StddevSampCompactList
