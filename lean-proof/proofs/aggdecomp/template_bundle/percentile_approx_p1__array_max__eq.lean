import LeanDBProof.PropertySkeleton.Bundle.Decomp
import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace PercentileApproxP1ArrayMax

abbrev AggSchema (outName : ColName) (α : Type) : Schema :=
  [{ name := outName, type := α }]

abbrev RecombineSchema (outName : ColName) (α : Type) : Schema :=
  AggSchema outName α

noncomputable def percentile_approx_p1
    {RowSchema : Schema} (colName outName : ColName) (α : Type)
    [LinearOrder α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema outName α)) :=
  Expr.consRow outName (Expr.max colName) Expr.nilRow

noncomputable def array_max
    (outName : ColName) (α : Type) [LinearOrder α]
    {KeySchema : Schema} :
    Database (KeySchema ⊕ AggSchema outName α) →
      Row (RecombineSchema outName α) :=
  fun db =>
    (List.fold1 (max : α → α → α)
      (db.skipNullColumn
        (ColumnRef.appendRight KeySchema (ColumnRef.head :
          ColumnRef (AggSchema outName α) outName α))), ())

def eqRel (outName : ColName) (α : Type) :
    Option (Row (AggSchema outName α)) →
      Row (RecombineSchema outName α) → Prop :=
  fun global recombined => global = some recombined

set_option linter.flexible false in
noncomputable def triple
    {RowSchema : Schema} (colName outName : ColName) (α : Type)
    [LinearOrder α] [FindCol RowSchema colName α] :
    DecompTriple RowSchema (AggSchema outName α) (RecombineSchema outName α) :=
{ agg := percentile_approx_p1 colName outName α,
  recombine := array_max outName α,
  rel := eqRel outName α,
  decomp := by
    intro KeySchema inst key db
    unfold eqRel array_max percentile_approx_p1
    simp [runExpr]
    let c : ColumnRef RowSchema colName α := FindCol.proof
    have hperm := Database.skipNullColumn_groupBy_perm c key db
    have hfold :
        List.fold1 (max : α → α → α) (db.skipNullColumn c) =
          List.fold1 (max : α → α → α)
            (((Database.groupBy key db).map
              (fun pair => pair.subDB.skipNullColumn c)).flatten) := by
      exact (List.fold1_perm_eq (max : α → α → α) hperm).symm
    rw [hfold]
    rw [List.fold1_flatten_eq_fold1_filterMap]
    simp [c, Database.skipNullColumn_eq, Row.getCol_appendRight, Row.getCol]
}

theorem percentile_approx_p1_array_max_eq_replace
    {PreInput : Type} {RowSchema KeySchema : Schema}
    (colName outName : ColName) (α : Type)
    [LinearOrder α] [FindCol RowSchema colName α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    eqRel outName α
      (runExpr (percentile_approx_p1 colName outName α)
        (runPipeline pre input))
      (array_max outName α
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp
              (DFOp.agg (percentile_approx_p1 colName outName α))
              Pipeline.nil))
          input)) := by
  exact (triple colName outName α).replace key pre input

end PercentileApproxP1ArrayMax
