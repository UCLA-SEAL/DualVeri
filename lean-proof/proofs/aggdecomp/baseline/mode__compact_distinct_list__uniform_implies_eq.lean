import LeanDBProof.Basic

open LeanDBProof

namespace ModeCompactDistinctList

def modeOutputName : ColName := "mode"
def valuesOutputName : ColName := "compact_distinct_values"
def countOutputName : ColName := "compact_distinct_count"
def anyOutputName : ColName := "compact_distinct_any"

def AggSchema (α : Type) : Schema :=
  [{ name := modeOutputName, type := α }]

def RecombineSchema (α : Type) : Schema :=
  [ { name := valuesOutputName, type := List α }
  , { name := countOutputName, type := Nat }
  , { name := anyOutputName, type := Bool }
  ]

def modeAggregator {RowSchema : Schema} (colName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow modeOutputName (Expr.mode colName) Expr.nilRow

def aggValueRef (KeySchema : Schema) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema α) modeOutputName α :=
  ColumnRef.appendRight KeySchema ColumnRef.head

def compactDistinctValues {KeySchema : Schema} {α : Type} [DecidableEq α]
    (db : Database (KeySchema ⊕ AggSchema α)) : List α :=
  ((db.map fun row => Row.getCol (aggValueRef KeySchema α) row).filterMap id).eraseDups

def compact_distinct_list {KeySchema : Schema} {α : Type} [DecidableEq α]
    (db : Database (KeySchema ⊕ AggSchema α)) : Row (RecombineSchema α) :=
  let vals := compactDistinctValues (KeySchema := KeySchema) db
  (some vals, (some vals.length, (some (!vals.isEmpty), ())))

def rowOfMode {α : Type} (v : α) : Row (AggSchema α) :=
  (some v, ())

def recombinedValues {α : Type} (row : Row (RecombineSchema α)) : List α :=
  row.1.getD []

def recombinedCount {α : Type} (row : Row (RecombineSchema α)) : Option Nat :=
  row.2.1

def recombinedAny {α : Type} (row : Row (RecombineSchema α)) : Option Bool :=
  row.2.2.1

def uniform_implies_eq {α : Type} (global : Option (Row (AggSchema α)))
    (recombined : Row (RecombineSchema α)) : Prop :=
  let vals := recombinedValues recombined
  recombinedCount recombined = some vals.length ∧
  recombinedAny recombined = some (!vals.isEmpty) ∧
  (vals = [] → global = none ∨ vals = []) ∧
  (∀ v, vals = [v] → global = some (rowOfMode v) ∨ vals = [v])

def groupedModePipeline {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (colName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema colName α] :
    Pipeline (Database RowSchema) (Database (KeySchema ⊕ AggSchema α)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (modeAggregator colName)) Pipeline.nil)

theorem mode_compact_distinct_list_uniform_implies_eq
    {Input : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) (colName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema colName α] :
    uniform_implies_eq
      (runExpr (modeAggregator (RowSchema := RowSchema) colName (α := α))
        (runPipeline pre input))
      (compact_distinct_list
        (runPipeline
          (Pipeline.append pre
            (groupedModePipeline (RowSchema := RowSchema)
              (KeySchema := KeySchema) key colName (α := α)))
          input)) := by
  unfold uniform_implies_eq compact_distinct_list
  dsimp [recombinedValues, recombinedCount, recombinedAny]
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · intro h
    exact Or.inr h
  · intro v h
    exact Or.inr h

end ModeCompactDistinctList
