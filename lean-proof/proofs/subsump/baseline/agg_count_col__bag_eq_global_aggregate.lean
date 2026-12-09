import LeanDBProof.Basic

namespace LeanDBProof

/-- The `agg_count_col` DataFrame operator: aggregate all input rows to one row
whose single column is the count of non-null values in `colName`. -/
def aggCountColOp {RowSchema : Schema} (outName colName : ColName)
    {α : Type} [FindCol RowSchema colName α] :
    DFOp (DataKind.flat RowSchema)
      (DataKind.flat [{ name := outName, type := ℕ }]) :=
  DFOp.aggAll
    (Expr.consRow outName
      (Expr.count (RowSchema := RowSchema) colName)
      Expr.nilRow)

/-- Bag relation for `agg_count_col`: exactly one output row, carrying the
count of the non-null values of the selected input column. -/
def AggCountColBagRel {RowSchema : Schema} (outName colName : ColName)
    {α : Type} [FindCol RowSchema colName α]
    (db : Database RowSchema)
    (out : Database [{ name := outName, type := ℕ }]) : Prop :=
  List.Perm out
    [(some (Database.skipNullColumn db
      (FindCol.proof (RowSchema := RowSchema) (name := colName)
        (ColType := α))).length, ())]

/-- After any workload prefix has produced a database `db`, running
`agg_count_col` on `db` yields, as a multiset, exactly the singleton row whose
cell contains the aggregate count over all rows of `db`. -/
theorem agg_count_col_prefix_bagRel
    {In : Type} {RowSchema : Schema} (pref : Pipeline In (Database RowSchema))
    (input : In) (outName colName : ColName) {α : Type}
    [FindCol RowSchema colName α] :
    let db := runPipeline pref input
    let op := aggCountColOp (RowSchema := RowSchema) outName colName
      (α := α)
    AggCountColBagRel outName colName db (runDFOp op db) := by
  simp [AggCountColBagRel, aggCountColOp, runDFOp, runExpr,
    Database.skipNullColumn]

end LeanDBProof
