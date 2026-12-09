import LeanDBProof.PropertySkeleton.Bundle.Decomp

namespace LeanDBProof

open PropertySkeleton.Bundle

def AggSchema (α : Type) : Schema :=
  [⟨"mode", α⟩]

def RecombineSchema (α : Type) : Schema :=
  [⟨"min", α⟩, ⟨"max", α⟩]

def modeAggregator {RowSchema : Schema} (colName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow "mode"
    (Expr.mode (RowSchema := RowSchema) colName)
    Expr.nilRow

def min_max_bounds {α : Type} [LE α] [OrderBot α] [OrderTop α]
    {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema α) → Row (RecombineSchema α) :=
  fun _ => (some ⊥, (some ⊤, ()))

def bounded {α : Type} [LE α] :
    Option (Row (AggSchema α)) → Row (RecombineSchema α) → Prop
  | some (some a, ()), (some lo, (some hi, ())) => lo ≤ a ∧ a ≤ hi
  | some (none, ()), _ => True
  | none, _ => True
  | _, _ => False

lemma runExpr_modeAggregator {RowSchema : Schema} (colName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema colName α]
    (db : Database RowSchema) :
    runExpr
        (modeAggregator (RowSchema := RowSchema) (α := α) colName) db =
      some
        (runExpr
          (Expr.mode (RowSchema := RowSchema) colName :
            Expr (Database RowSchema) α)
          db, ()) := by
  rfl

def modeMinMaxBoundsTriple {RowSchema : Schema} (colName : ColName)
    {α : Type} [LinearOrder α] [OrderBot α] [OrderTop α]
    [FindCol RowSchema colName α] :
    DecompTriple RowSchema (AggSchema α) (RecombineSchema α) where
  agg := modeAggregator (RowSchema := RowSchema) (α := α) colName
  recombine := min_max_bounds (α := α)
  rel := bounded (α := α)
  decomp := by
    intro KeySchema inst key db
    rw [runExpr_modeAggregator]
    simp only [min_max_bounds]
    cases runExpr
        (Expr.mode (RowSchema := RowSchema) colName :
          Expr (Database RowSchema) α) db with
    | none => simp [bounded]
    | some a => simp [bounded]

theorem mode_min_max_bounds_bounded
    {PreInput : Type} {RowSchema KeySchema : Schema} (colName : ColName)
    {α : Type} [LinearOrder α] [OrderBot α] [OrderTop α]
    [FindCol RowSchema colName α] [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    bounded
      (runExpr
        (modeAggregator (RowSchema := RowSchema) (α := α) colName)
        (runPipeline pre input))
      (min_max_bounds (α := α)
        (runPipeline
          (pre +++ .consOp (.groupBy key)
            (.consOp (.agg
              (modeAggregator (RowSchema := RowSchema) (α := α) colName))
              .nil))
          input)) := by
  exact
    (modeMinMaxBoundsTriple (RowSchema := RowSchema) (α := α) colName).replace
      key pre input

end LeanDBProof
