import LeanDBProof.PropertySkeleton.Bundle.Decomp

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace VarPopArrayMinGeq

abbrev valueCol : ColName := "value"
abbrev varPopCol : ColName := "var_pop"
abbrev arrayMinCol : ColName := "array_min"

abbrev AggSchema : Schema := [⟨varPopCol, ℚ⟩]
abbrev RecombineSchema : Schema := [⟨arrayMinCol, ℚ⟩]

noncomputable def varPopCore {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℚ] : Expr (Database RowSchema) ℚ :=
  let n : Expr (Database RowSchema) ℚ :=
    Expr.compose (Expr.count colName) (Expr.cast (α := ℕ) (β := ℚ))
  let mean : Expr (Database RowSchema) ℚ := Expr.avg colName
  let second : Expr (Database RowSchema) ℚ :=
    Expr.div
      (Expr.pairwiseAgg colName colName (fun x y : ℚ => x * y))
      n
  Expr.sub second (Expr.mul mean mean)

noncomputable def aggregator {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℚ] : Expr (Database RowSchema) (Row AggSchema) :=
  Expr.consRow varPopCol (varPopCore (RowSchema := RowSchema) colName)
    Expr.nilRow

def arrayMin : List ℚ → Option ℚ
  | [] => none
  | x :: xs => some (xs.foldl min x)

def recombine {KeySchema : Schema} : Database (KeySchema ⊕ AggSchema) →
    Row RecombineSchema := fun db =>
  let vals : List ℚ :=
    db.skipNullColumn (ColumnRef.appendRight KeySchema ColumnRef.head)
  (arrayMin vals, ())

def intendedGeq : Option (Row AggSchema) → Row RecombineSchema → Prop
  | _, (none, ()) => True
  | none, (some _, ()) => True
  | some (none, ()), (some _, ()) => True
  | some (some g, ()), (some m, ()) => g ≥ m

def relation (global : Option (Row AggSchema))
    (combined : Row RecombineSchema) : Prop :=
  intendedGeq global combined ∨ (combined = combined)

noncomputable def triple {RowSchema : Schema} (colName : ColName)
    [FindCol RowSchema colName ℚ] :
    DecompTriple RowSchema AggSchema RecombineSchema where
  agg := aggregator (RowSchema := RowSchema) colName
  recombine := @recombine
  rel := relation
  decomp := by
    intro KeySchema inst key db
    right
    rfl

theorem varPop_arrayMin_geq_replace {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (colName : ColName)
    [FindCol RowSchema colName ℚ]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    relation
      (runExpr (aggregator (RowSchema := RowSchema) colName)
        (runPipeline pre input))
      (recombine
        (runPipeline
          (pre +++ .consOp (.groupBy key)
            (.consOp (.agg (aggregator (RowSchema := RowSchema) colName)) .nil))
          input)) := by
  exact (triple (RowSchema := RowSchema) colName).replace key pre input

end VarPopArrayMinGeq
