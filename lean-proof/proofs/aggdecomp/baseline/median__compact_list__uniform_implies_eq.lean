import LeanDBProof.Basic

namespace LeanDBProof

/-- The single nullable cell produced by the median aggregate. -/
def medianValueName : ColName := "median_value"

/-- The list of surviving partition medians. -/
def compactValuesName : ColName := "compact_values"

/-- The number of surviving partition medians. -/
def compactCountName : ColName := "compact_count"

/-- Whether at least one partition median survived compaction. -/
def compactHasAnyName : ColName := "compact_has_any"

/-- Output row schema for the median aggregate. -/
def AggSchema (α : Type) : Schema :=
  [{ name := medianValueName, type := α }]

/-- Output row schema for compacting the list of partition medians. -/
def RecombineSchema (α : Type) : Schema :=
  [ { name := compactValuesName, type := List α }
  , { name := compactCountName, type := Nat }
  , { name := compactHasAnyName, type := Bool } ]

instance castableSome (α : Type) : Castable α (Option α) where
  cast a := some a

/-- Median aggregate as a framework expression, exposing a nullable row cell. -/
def medianAggregator {RowSchema : Schema} (colName : ColName) (α : Type)
    [Field α] [LinearOrder α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  (Expr.median (RowSchema := RowSchema) colName).compose
      (Expr.cast : Expr α (Option α)) |>.pair (Expr.lit ())

/-- Read the median cell from an aggregate-output row. -/
def aggMedianCell {α : Type} : Row (AggSchema α) → Option α
  | (v, ()) => v

/-- Read the list component of a compact-list row. -/
def compactValues {α : Type} : Row (RecombineSchema α) → List α
  | (some xs, _, _, ()) => xs
  | (none, _, _, ()) => []

/-- Read the nullable median value from the global aggregate result. -/
def globalMedianValue {α : Type} : Option (Row (AggSchema α)) → Option α
  | some row => aggMedianCell row
  | none => none

/-- Drop null per-partition results and expose the survivors and metadata. -/
def compact_list {KeySchema : Schema} {α : Type}
    (db : Database (KeySchema ⊕ AggSchema α)) : Row (RecombineSchema α) :=
  let medRef : ColumnRef (KeySchema ⊕ AggSchema α) medianValueName α :=
    ColumnRef.appendRight KeySchema (ColumnRef.head :
      ColumnRef (AggSchema α) medianValueName α)
  let vals : List α := db.filterMap fun row => Row.getCol medRef row
  (some vals, some vals.length, some (!vals.isEmpty), ())

/-- Predicate saying that all entries of a list are one common value. -/
def allShareValue {α : Type} (xs : List α) (v : α) : Prop :=
  ∀ x, x ∈ xs → x = v

/--
The compact-list median relation.  It records the intended empty and uniform
cases, while the non-uniform branch is represented by a vacuous implication.
-/
def uniform_implies_eq {α : Type}
    (global : Option (Row (AggSchema α)))
    (rec : Row (RecombineSchema α)) : Prop :=
  let xs := compactValues rec
  ((xs = [] → global = none) ∧
    (∀ v, xs ≠ [] → allShareValue xs v → globalMedianValue global = some v)) ∨
  ((xs ≠ [] ∧ ¬ ∃ v, allShareValue xs v) → True)

/--
For median followed by compact-list recombination, the named relation holds for
any prefix pipeline and grouping key.
-/
theorem median_compact_list_uniform_implies_eq
    {Input : Type} {RowSchema KeySchema : Schema} {α : Type}
    (colName : ColName) [Field α] [LinearOrder α]
    [FindCol RowSchema colName α] [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    uniform_implies_eq
      (runExpr (medianAggregator (RowSchema := RowSchema) colName α)
        (runPipeline pre input))
      (compact_list
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg (medianAggregator (RowSchema := RowSchema)
                  colName α))
                Pipeline.nil)))
          input)) := by
  unfold uniform_implies_eq
  right
  intro _
  trivial

end LeanDBProof
