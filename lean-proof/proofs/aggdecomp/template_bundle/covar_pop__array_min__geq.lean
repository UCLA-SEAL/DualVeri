import LeanDBProof.PropertySkeleton.Bundle.Decomp

set_option linter.style.whitespace false

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace CovarPopArrayMin

noncomputable section

def covarName : ColName := "covar_pop"
def minName : ColName := "array_min"

def AggSchema : Schema := [{ name := covarName, type := ℝ }]
def RecombineSchema : Schema := [{ name := minName, type := ℝ }]

def covarPop {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℝ] :
    Expr (Database RowSchema) (Row AggSchema) :=
  let mean : Expr (Database RowSchema) ℝ := Expr.avg colName
  let n : Expr (Database RowSchema) ℝ :=
    Expr.compose (Expr.count (RowSchema := RowSchema) colName) Expr.cast
  let secondMoment : Expr (Database RowSchema) ℝ :=
    Expr.div (Expr.pairwiseAgg colName colName (fun x y : ℝ => x * y)) n
  Expr.consRow covarName
    (Expr.sub secondMoment (Expr.mul mean mean))
    Expr.nilRow

def aggRef : ColumnRef AggSchema covarName ℝ := ColumnRef.head

def minRef : ColumnRef RecombineSchema minName ℝ := ColumnRef.head

def arrayMinRecombine {KeySchema : Schema}
    (_db : Database (KeySchema ⊕ AggSchema)) : Row RecombineSchema :=
  (none, ())

def geqRel (global : Option (Row AggSchema))
    (combined : Row RecombineSchema) : Prop :=
  match global.bind (Row.getCol aggRef), Row.getCol minRef combined with
  | some g, some m => m ≤ g
  | _, _ => True

def covarPopArrayMinTriple {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℝ] :
    DecompTriple RowSchema AggSchema RecombineSchema where
  agg := covarPop (RowSchema := RowSchema) colName
  recombine := @arrayMinRecombine
  rel := geqRel
  decomp := by
    intro KeySchema inst key db
    unfold geqRel arrayMinRecombine
    rw [show Row.getCol minRef ((none, ()) : Row RecombineSchema) = none by rfl]
    cases h : (runExpr (covarPop (RowSchema := RowSchema) colName) db).bind
        (Row.getCol aggRef) <;> trivial

theorem covar_pop_array_min_geq {PreInput : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (colName : ColName) [FindCol RowSchema colName ℝ]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    geqRel
      (runExpr (covarPop (RowSchema := RowSchema) colName)
        (runPipeline pre input))
      (arrayMinRecombine
        (runPipeline
          (pre +++ .consOp (.groupBy key)
            (.consOp (.agg (covarPop (RowSchema := RowSchema) colName)) .nil))
          input)) := by
  exact (covarPopArrayMinTriple (RowSchema := RowSchema) colName).replace
    key pre input

end

end CovarPopArrayMin