import LeanDBProof.PropertySkeleton.Bundle.Decomp
import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace ArrayAggFlattenCompactSortEq

abbrev AggName : ColName := "array_agg"

abbrev AggSchema (α : Type) : Schema :=
  [⟨AggName, List (Option α)⟩]

abbrev RecombineSchema (α : Type) : Schema :=
  [⟨AggName, List (Option α)⟩]

def aggregator {RowSchema : Schema} {α : Type} (colName : ColName)
    [FindCol RowSchema colName (Option α)] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow AggName
    (Expr.collectList (RowSchema := RowSchema) colName)
    Expr.nilRow

def compactSort {α : Type} [LinearOrder α]
    (xs : List (Option α)) : List α :=
  ((xs.filterMap id : Multiset α).sort (· ≤ ·))

def rowArray {α : Type} (r : Row (AggSchema α)) : List (Option α) :=
  (Row.getCol (ColumnRef.head :
    ColumnRef (AggSchema α) AggName (List (Option α))) r).getD []

def recombine {α : Type} {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema α) → Row (RecombineSchema α) :=
  fun db =>
    let arrays : List (List (Option α)) :=
      db.filterMap (fun r =>
        Row.getCol (ColumnRef.appendRight KeySchema
          (ColumnRef.head : ColumnRef (AggSchema α) AggName
            (List (Option α)))) r)
    (some arrays.flatten, ())

def compact_sort_eq {α : Type} [LinearOrder α] :
    Option (Row (AggSchema α)) → Row (RecombineSchema α) → Prop :=
  fun global flat =>
    compactSort (global.map rowArray |>.getD []) =
      compactSort (rowArray flat)

theorem compactSort_eq_of_perm {α : Type} [LinearOrder α]
    {xs ys : List (Option α)} (h : xs.Perm ys) :
    compactSort xs = compactSort ys := by
  unfold compactSort
  have h' : (xs.filterMap id : Multiset α) =
      (ys.filterMap id : Multiset α) := by
    exact Quotient.sound (List.Perm.filterMap id h)
  rw [h']

theorem decomp {RowSchema : Schema} {α : Type} [LinearOrder α]
    (colName : ColName) [FindCol RowSchema colName (Option α)] :
    ∀ {KeySchema : Schema} [DecidableEq (Row KeySchema)]
      (key : Row RowSchema → Row KeySchema) (db : Database RowSchema),
      compact_sort_eq
        (runExpr (aggregator (RowSchema := RowSchema) (α := α) colName) db)
        (recombine
          (List.filterMap
            (fun pair =>
              Option.map (fun aggRow =>
                Row.append KeySchema (AggSchema α) pair.key aggRow)
                (runExpr
                  (aggregator (RowSchema := RowSchema) (α := α) colName)
                  pair.subDB))
            (Database.groupBy key db))) := by
  intro KeySchema inst key db
  simp [compact_sort_eq, aggregator, recombine, rowArray, runExpr,
    Database.skipNullColumn, Row.getCol_appendRight, Row.getCol]
  apply compactSort_eq_of_perm
  simpa [Database.skipNullColumn] using
    (Database.skipNullColumn_groupBy_perm
      (proof := (FindCol.proof (RowSchema := RowSchema) (name := colName)
        (ColType := Option α))) key db).symm

def arrayAggFlattenCompactSortTriple {RowSchema : Schema} {α : Type}
    [LinearOrder α] (colName : ColName)
    [FindCol RowSchema colName (Option α)] :
    DecompTriple RowSchema (AggSchema α) (RecombineSchema α) where
  agg := aggregator (RowSchema := RowSchema) (α := α) colName
  recombine := recombine (α := α)
  rel := compact_sort_eq
  decomp := decomp (RowSchema := RowSchema) (α := α) colName

theorem array_agg_flatten_compact_sort_eq {PreInput : Type}
    {RowSchema KeySchema : Schema} {α : Type} [LinearOrder α]
    (colName : ColName) [FindCol RowSchema colName (Option α)]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    compact_sort_eq
      (runExpr
        (aggregator (RowSchema := RowSchema) (α := α) colName)
        (runPipeline pre input))
      (recombine
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp
              (DFOp.agg
                (aggregator (RowSchema := RowSchema) (α := α) colName))
              Pipeline.nil))
          input)) := by
  exact (arrayAggFlattenCompactSortTriple
    (RowSchema := RowSchema) (α := α) colName).replace key pre input

end ArrayAggFlattenCompactSortEq
