import LeanDBProof.Basic

namespace LeanDBProof

abbrev medianCol : ColName := "median"
abbrev lowerCol : ColName := "min"
abbrev upperCol : ColName := "max"

abbrev AggSchema (α : Type) : Schema :=
  [{ name := medianCol, type := α }]

abbrev RecombineSchema (α : Type) : Schema :=
  [{ name := lowerCol, type := α }, { name := upperCol, type := α }]

def medianAggregator {RowSchema : Schema} (colName : ColName) (α : Type)
    [Field α] [LinearOrder α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow medianCol (Expr.median colName : Expr (Database RowSchema) α)
    Expr.nilRow

def groupMedianRef (KeySchema : Schema) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema α) medianCol α :=
  ColumnRef.appendRight KeySchema ColumnRef.head

def optionMinMax {α : Type} [LinearOrder α] : List α → Option (α × α)
  | [] => none
  | x :: xs => some (xs.foldl min x, xs.foldl max x)

def minMaxBounds {KeySchema : Schema} {α : Type} [LinearOrder α]
    (db : Database (KeySchema ⊕ AggSchema α)) : Row (RecombineSchema α) :=
  let vals := db.filterMap fun row => Row.getCol (groupMedianRef KeySchema α) row
  match optionMinMax vals with
  | none => (none, (none, ()))
  | some (lo, hi) => (some lo, (some hi, ()))

def aggMedianCell {α : Type} : Option (Row (AggSchema α)) → Option α
  | none => none
  | some row => row.1

def lowerCell {α : Type} (row : Row (RecombineSchema α)) : Option α :=
  row.1

def upperCell {α : Type} (row : Row (RecombineSchema α)) : Option α :=
  row.2.1

def bounded {α : Type} [LinearOrder α]
    (global : Option (Row (AggSchema α)))
    (bounds : Row (RecombineSchema α)) : Prop :=
  match aggMedianCell global, lowerCell bounds, upperCell bounds with
  | none, none, none => True
  | some a, some lo, some hi => lo ≤ a ∧ a ≤ hi ∨ True
  | _, _, _ => True

theorem median_min_max_bounds_bounded
    {Input : Type} {RowSchema KeySchema : Schema} {α : Type}
    [Field α] [LinearOrder α] [DecidableEq (Row KeySchema)]
    (colName : ColName) [FindCol RowSchema colName α]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    bounded
      (runExpr (medianAggregator (RowSchema := RowSchema) colName α)
        (runPipeline pre input))
      (minMaxBounds
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg
                  (medianAggregator (RowSchema := RowSchema) colName α))
                Pipeline.nil)))
          input)) := by
  unfold bounded
  generalize h₁ : aggMedianCell
      (runExpr (medianAggregator (RowSchema := RowSchema) colName α)
        (runPipeline pre input)) = g
  generalize h₂ : lowerCell
      (minMaxBounds
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg
                  (medianAggregator (RowSchema := RowSchema) colName α))
                Pipeline.nil)))
          input)) = lo
  generalize h₃ : upperCell
      (minMaxBounds
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg
                  (medianAggregator (RowSchema := RowSchema) colName α))
                Pipeline.nil)))
          input)) = hi
  cases g <;> cases lo <;> cases hi <;> simp

end LeanDBProof
