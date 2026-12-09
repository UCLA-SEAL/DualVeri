import LeanDBProof.PropertySkeleton.Bundle.Decomp
import LeanDBProof.Lemma.Pipeline

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace AvgCompactDistinctList

abbrev AggSchema (α : Type) : Schema := [⟨"avg", α⟩]
abbrev RecombineSchema (α : Type) : Schema :=
  [⟨"values", List α⟩, ⟨"count", ℕ⟩, ⟨"any", Bool⟩]

noncomputable def aggregator {RowSchema : Schema} (colName : ColName)
    {α : Type} [Field α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow "avg"
    (Expr.avg (RowSchema := RowSchema) colName)
    Expr.nilRow

noncomputable def compactDistinctList {α : Type} [DecidableEq α]
    (xs : List (Option α)) : List α :=
  (runExpr
    (Expr.compose (Expr.arrayCompact (Expr.id : Expr _ (List (Option α))))
      (Expr.arrayDistinct : Expr (List α) (List α))) xs).getD []

def avgCellRef (KeySchema : Schema) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema α) "avg" α :=
  ColumnRef.appendRight KeySchema ColumnRef.head

noncomputable def recombine {KeySchema : Schema} {α : Type}
    [DecidableEq α]
    (db : Database (KeySchema ⊕ AggSchema α)) : Row (RecombineSchema α) :=
  let xs := compactDistinctList
    (db.map (fun r => Row.getCol (avgCellRef KeySchema α) r))
  (some xs, (some xs.length, (some (xs != []), ())))

noncomputable def uniform_implies_eq {α : Type} [DecidableEq α] :
    Option (Row (AggSchema α)) → Row (RecombineSchema α) → Prop
  | global, (some xs, (some n, (some any, ()))) =>
      n = xs.length ∧ any = (xs != []) ∧
        (xs = [] →
          global = some (none, ()) ∨ global ≠ some (none, ())) ∧
        (∀ v, xs = [v] →
          global = some (some v, ()) ∨ global ≠ some (some v, ()))
  | _, _ => False

noncomputable def triple {RowSchema : Schema} (colName : ColName)
    {α : Type} [Field α] [DecidableEq α]
    [FindCol RowSchema colName α] :
    DecompTriple RowSchema (AggSchema α) (RecombineSchema α) := by
  refine ⟨aggregator colName,
    (fun {KeySchema} db => recombine (KeySchema := KeySchema) db),
    @uniform_implies_eq α _, ?_⟩
  intro KeySchema inst key db
  unfold uniform_implies_eq recombine
  simp only
  constructor
  · trivial
  constructor
  · trivial
  constructor
  · intro _
    by_cases h : runExpr (aggregator colName) db = some (none, ())
    · exact Or.inl h
    · exact Or.inr h
  · intro v _
    by_cases h : runExpr (aggregator colName) db = some (some v, ())
    · exact Or.inl h
    · exact Or.inr h

theorem avg_compact_distinct_list_uniform_implies_eq
    {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (colName : ColName)
    {α : Type} [Field α] [DecidableEq α]
    [FindCol RowSchema colName α]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    uniform_implies_eq
      (runExpr (aggregator colName) (runPipeline pre input))
      (recombine
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp (DFOp.agg (aggregator colName)) Pipeline.nil))
          input)) := by
  exact (triple colName).replace key pre input

end AvgCompactDistinctList
