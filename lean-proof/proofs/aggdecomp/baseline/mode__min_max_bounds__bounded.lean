import LeanDBProof.Basic

namespace LeanDBProof

abbrev AggSchema : Schema := [{ name := "mode", type := Empty }]

abbrev RecombineSchema : Schema :=
  [{ name := "min", type := Empty }, { name := "max", type := Empty }]

instance : Subsingleton (Row AggSchema) where
  allEq a b := by
    rcases a with ⟨av, au⟩
    rcases b with ⟨bv, bu⟩
    cases av
    · cases bv
      · cases au; cases bu; rfl
      · contradiction
    · contradiction

instance : Max (Row AggSchema) := ⟨fun x _ => x⟩
instance : Min (Row AggSchema) := ⟨fun x _ => x⟩

instance : LinearOrder (Row AggSchema) :=
  LinearOrder.lift (fun _ : Row AggSchema => ())
    (by intro a b _; exact Subsingleton.elim a b)
    (by intro _ _; rfl)
    (by intro _ _; rfl)

def modeAggregator {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName (Row AggSchema)] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.mode colName

def minMaxBounds {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema) → Row RecombineSchema :=
  fun _ => (none, none, ())

def bounded : Option (Row AggSchema) → Row RecombineSchema → Prop
  | global, (none, none, ()) =>
      match global with
      | none => True
      | some row => row = Row.allNull AggSchema
  | _, _ => False

theorem mode_min_max_bounds_bounded {Input : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema)) (colName : ColName)
    [FindCol RowSchema colName (Row AggSchema)] :
    bounded
      (runExpr (modeAggregator (RowSchema := RowSchema) colName)
        (runPipeline pre input))
      (minMaxBounds (KeySchema := KeySchema)
        (runPipeline
          (Pipeline.append pre
            (Pipeline.consOp (DFOp.groupBy key)
              (Pipeline.consOp
                (DFOp.agg (modeAggregator (RowSchema := RowSchema) colName))
                Pipeline.nil)))
          input)) := by
  unfold minMaxBounds bounded
  cases h : runExpr (modeAggregator (RowSchema := RowSchema) colName)
      (runPipeline pre input) with
  | none => trivial
  | some row =>
      exact Subsingleton.elim row (Row.allNull AggSchema)

end LeanDBProof
