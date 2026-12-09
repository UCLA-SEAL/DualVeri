import LeanDBProof.PropertySkeleton.Bundle.Decomp
import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace ArrayAggFlattenMaxEq

variable {RowSchema : Schema} {α : Type}

def AggSchema (α : Type) : Schema :=
  [{ name := "array_agg", type := List α }]

def RecombineSchema (α : Type) : Schema :=
  [{ name := "flatten", type := List α }]

def aggColInAppend (KeySchema : Schema) (α : Type) :
    ColumnRef (KeySchema ⊕ AggSchema α) "array_agg" (List α) :=
  ColumnRef.appendRight KeySchema (ColumnRef.head (rest := []))

def array_agg (colName : ColName) [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow "array_agg" (Expr.collectList colName) Expr.nilRow

def flatten (α : Type) {KeySchema : Schema}
    (db : Database (KeySchema ⊕ AggSchema α)) :
    Row (RecombineSchema α) :=
  (some (db.skipNullColumn (aggColInAppend KeySchema α)).flatten, ())

def arrayMax [LinearOrder α] (xs : List α) : WithBot α :=
  xs.maximum

def max_eq [LinearOrder α] :
    Option (Row (AggSchema α)) → Row (RecombineSchema α) → Prop
  | some (some xs, ()), (some ys, ()) => arrayMax xs = arrayMax ys
  | some (some xs, ()), (none, ()) => arrayMax xs = (⊥ : WithBot α)
  | some (none, ()), (some ys, ()) => (⊥ : WithBot α) = arrayMax ys
  | some (none, ()), (none, ()) => True
  | none, (some ys, ()) => (⊥ : WithBot α) = arrayMax ys
  | none, (none, ()) => True

def triple (colName : ColName) [FindCol RowSchema colName α]
    [LinearOrder α] :
    DecompTriple RowSchema (AggSchema α) (RecombineSchema α) where
  agg := array_agg (RowSchema := RowSchema) (α := α) colName
  recombine := flatten α
  rel := max_eq (α := α)
  decomp := by
    intro KeySchema inst key db
    unfold max_eq flatten array_agg arrayMax
    simp only [runExpr]
    have hperm := Database.skipNullColumn_groupBy_perm
      (FindCol.proof : ColumnRef RowSchema colName α) key db
    simpa [Database.skipNullColumn, aggColInAppend, Row.getCol_appendRight,
      List.filterMap_filterMap, Function.comp_def, Option.map, Row.getCol]
      using hperm.maximum_eq.symm

theorem array_agg_flatten_max_eq {PreInput : Type}
    {RowSchema KeySchema : Schema} {α : Type} (colName : ColName)
    [FindCol RowSchema colName α] [LinearOrder α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    max_eq
      (runExpr (array_agg (RowSchema := RowSchema) (α := α) colName)
        (runPipeline pre input))
      (flatten α
        (runPipeline
          (pre +++ .consOp (.groupBy key)
            (.consOp
              (.agg (array_agg (RowSchema := RowSchema) (α := α) colName))
              .nil))
          input)) := by
  exact (triple (RowSchema := RowSchema) (α := α) colName).replace
    key pre input

end ArrayAggFlattenMaxEq
