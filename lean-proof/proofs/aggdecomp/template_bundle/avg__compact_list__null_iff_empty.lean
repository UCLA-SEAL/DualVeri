import LeanDBProof.PropertySkeleton.Bundle.Decomp
import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

set_option linter.flexible false

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace AvgCompactList

def AggValueName : ColName := "avg"
def ValuesName : ColName := "values"
def CountName : ColName := "count"
def AnyName : ColName := "any"

def AggSchema (α : Type) : Schema := [⟨AggValueName, α⟩]

def RecombineSchema (α : Type) : Schema :=
  [⟨ValuesName, List α⟩, ⟨CountName, Nat⟩, ⟨AnyName, Bool⟩]

def aggregator {RowSchema : Schema} (colName : ColName) (α : Type)
    [Field α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow AggValueName
    (Expr.avg (RowSchema := RowSchema) (α := α) colName)
    Expr.nilRow

def aggCellRef (α : Type) : ColumnRef (AggSchema α) AggValueName α :=
  ColumnRef.head

def appendedAggCellRef (KeySchema : Schema) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema α) AggValueName α :=
  ColumnRef.appendRight KeySchema (aggCellRef α)

def compactValues {KeySchema : Schema} (α : Type)
    (db : Database (KeySchema ⊕ AggSchema α)) : List α :=
  db.filterMap (fun row => Row.getCol (appendedAggCellRef KeySchema α) row)

def recombine {KeySchema : Schema} (α : Type)
    (db : Database (KeySchema ⊕ AggSchema α)) : Row (RecombineSchema α) :=
  let vals := compactValues α db
  (some vals, (some vals.length, (some (decide (vals ≠ [])), ())))

def globalIsNull (α : Type) (out : Option (Row (AggSchema α))) : Prop :=
  match out with
  | none => True
  | some row => Row.getCol (aggCellRef α) row = none

def nullIffEmpty (α : Type) :
    Option (Row (AggSchema α)) → Row (RecombineSchema α) → Prop :=
  fun global compact =>
    (globalIsNull α global ↔ Row.getCol ColumnRef.head compact = some []) ∧
    Row.getCol (ColumnRef.tail ColumnRef.head) compact =
      (Row.getCol ColumnRef.head compact).map List.length ∧
    Row.getCol (ColumnRef.tail (ColumnRef.tail ColumnRef.head)) compact =
      (Row.getCol ColumnRef.head compact).map
        (fun vals => decide (vals ≠ []))

lemma global_null_iff_skip_empty {RowSchema : Schema} {colName : ColName}
    {α : Type} [Field α] [FindCol RowSchema colName α]
    (db : Database RowSchema) :
    globalIsNull α (runExpr (aggregator colName α) db) ↔
      db.skipNullColumn (FindCol.proof : ColumnRef RowSchema colName α) = [] := by
  simp [globalIsNull, aggregator, runExpr, aggCellRef, Row.getCol]

lemma compact_group_values_empty_iff {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] {colName : ColName} {α : Type}
    [Field α] [FindCol RowSchema colName α]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    compactValues α
      (List.filterMap
        (fun pair =>
          Option.map (fun aggRow =>
            Row.append KeySchema (AggSchema α) pair.key aggRow)
            (runExpr (aggregator colName α) pair.subDB))
        (Database.groupBy key db)) = [] ↔
      (((Database.groupBy key db).map
        (fun pair => pair.subDB.skipNullColumn
          (FindCol.proof : ColumnRef RowSchema colName α))).flatten) = [] := by
  simp [compactValues, aggregator, runExpr, appendedAggCellRef, aggCellRef]
  constructor
  · intro h pair hpair
    specialize h (Row.append KeySchema (AggSchema α) pair.key
      ((if pair.subDB.skipNullColumn
            (FindCol.proof : ColumnRef RowSchema colName α) = [] then
          none
        else
          some ((pair.subDB.skipNullColumn
                  (FindCol.proof : ColumnRef RowSchema colName α)).sum /
                ↑(pair.subDB.skipNullColumn
                  (FindCol.proof : ColumnRef RowSchema colName α)).length)), ()))
      pair hpair
      ((if pair.subDB.skipNullColumn
            (FindCol.proof : ColumnRef RowSchema colName α) = [] then
          none
        else
          some ((pair.subDB.skipNullColumn
                  (FindCol.proof : ColumnRef RowSchema colName α)).sum /
                ↑(pair.subDB.skipNullColumn
                  (FindCol.proof : ColumnRef RowSchema colName α)).length)), ()) rfl rfl
    simpa [Row.getCol_appendRight, Row.getCol] using h
  · intro h a pair hpair aggRow hrun happ
    subst a
    cases hrun
    have hp := h pair hpair
    simp [Row.getCol_appendRight, Row.getCol, hp]

lemma perm_nil_iff {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    xs = [] ↔ ys = [] := by
  constructor
  · intro hx
    subst hx
    exact h.symm.eq_nil
  · intro hy
    subst hy
    exact h.eq_nil

lemma compact_values_empty_iff {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] {colName : ColName} {α : Type}
    [Field α] [FindCol RowSchema colName α]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    compactValues α
      (List.filterMap
        (fun pair =>
          Option.map (fun aggRow =>
            Row.append KeySchema (AggSchema α) pair.key aggRow)
            (runExpr (aggregator colName α) pair.subDB))
        (Database.groupBy key db)) = [] ↔
      db.skipNullColumn
        (FindCol.proof : ColumnRef RowSchema colName α) = [] := by
  rw [compact_group_values_empty_iff key db]
  exact perm_nil_iff
    (Database.skipNullColumn_groupBy_perm
      (FindCol.proof : ColumnRef RowSchema colName α) key db)

def avgCompactListTriple {RowSchema : Schema} (colName : ColName) (α : Type)
    [Field α] [FindCol RowSchema colName α] :
    DecompTriple RowSchema (AggSchema α) (RecombineSchema α) where
  agg := aggregator colName α
  recombine := recombine α
  rel := nullIffEmpty α
  decomp := by
    intro KeySchema inst key db
    unfold nullIffEmpty recombine
    simp [global_null_iff_skip_empty,
      compact_values_empty_iff (colName := colName) key db,
      Row.getCol]

theorem avg_compact_list_null_iff_empty
    {PreInput : Type} {RowSchema KeySchema : Schema}
    (colName : ColName) (α : Type)
    [Field α] [FindCol RowSchema colName α]
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    nullIffEmpty α
      (runExpr (aggregator colName α) (runPipeline pre input))
      (recombine α
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp (DFOp.agg (aggregator colName α)) Pipeline.nil))
          input)) := by
  exact (avgCompactListTriple (RowSchema := RowSchema) colName α).replace
    key pre input

end AvgCompactList
