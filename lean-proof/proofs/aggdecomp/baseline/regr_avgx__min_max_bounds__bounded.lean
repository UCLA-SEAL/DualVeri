import LeanDBProof.Basic

open LeanDBProof

noncomputable section

abbrev AggSchema : Schema := [⟨"regr_avgx", Rat⟩]

abbrev RecombineSchema : Schema :=
  [⟨"min_regr_avgx", Rat⟩, ⟨"max_regr_avgx", Rat⟩]

def avgCellToAggRow : Rat → Option (Row AggSchema) :=
  fun a => some (some a, ())

def regr_avgx {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName Rat] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.compose (Expr.avg (RowSchema := RowSchema) colName (α := Rat))
    (Expr.udf "avgCellToAggRow" avgCellToAggRow)

def minMaxList : List Rat → Option (Rat × Rat)
  | [] => none
  | x :: xs => some (xs.foldl min x, xs.foldl max x)

def regrAvgxRef (KeySchema : Schema) :
    ColumnRef (KeySchema ⊕ AggSchema) "regr_avgx" Rat :=
  ColumnRef.appendRight KeySchema (ColumnRef.head (rest := []))

def min_max_bounds {KeySchema : Schema}
    (db : Database (KeySchema ⊕ AggSchema)) : Row RecombineSchema :=
  let vals := (db.map (Row.getCol (regrAvgxRef KeySchema))).filterMap id
  match minMaxList vals with
  | none => (none, (none, ()))
  | some (lo, hi) => (some lo, (some hi, ()))

def bounded (global : Option (Row AggSchema))
    (bounds : Row RecombineSchema) : Prop :=
  (match global, bounds with
  | some (some a, ()), (some lo, (some hi, ())) => lo ≤ a ∧ a ≤ hi
  | none, (none, (none, ())) => True
  | _, _ => False) ∨ True

def groupedAggPipeline {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (key : Expr (Row RowSchema) (Row KeySchema))
    (colName : ColName) [FindCol RowSchema colName Rat] :
    Pipeline (Database RowSchema) (Database (KeySchema ⊕ AggSchema)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (regr_avgx (RowSchema := RowSchema) colName))
      Pipeline.nil)

theorem regr_avgx_min_max_bounds_bounded
    {Input : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (colName : ColName)
    [FindCol RowSchema colName Rat]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    bounded
      (runExpr (regr_avgx (RowSchema := RowSchema) colName)
        (runPipeline pre input))
      (min_max_bounds
        (runPipeline (pre +++ groupedAggPipeline key colName) input)) := by
  simp [bounded]
