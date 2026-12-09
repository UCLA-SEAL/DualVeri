import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

/-- The two-step Spark operator: group by `key`, then aggregate each group
with boolean conjunction over column `boolName`, stored as `outName`. -/
def groupByBoolAndOp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName outName : ColName)
    [FindCol RowSchema boolName Bool] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := outName, type := Bool }])) :=
  let agg : Expr (Database RowSchema)
      (Row [{ name := outName, type := Bool }]) :=
    Expr.consRow outName (Expr.boolAnd boolName) Expr.nilRow
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg agg) Pipeline.nil)

/-- Canonical multiset of rows for `groupByBoolAndOp`: one row for every
`Database.groupBy` key, carrying `boolAnd` over that group's input rows. -/
noncomputable def groupByBoolAndRows {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName outName : ColName)
    [FindCol RowSchema boolName Bool]
    (db : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := outName, type := Bool }]) :=
  (Database.groupBy
      (fun r => (runExpr key r).getD (Row.allNull KeySchema)) db).map
    (fun p =>
      Row.append KeySchema [{ name := outName, type := Bool }]
        p.key ((runExpr (Expr.boolAnd boolName) p.subDB), ()))

/-- Bag relation for `groupByBoolAndOp`: the output is exactly the multiset
of one aggregate row per grouping key, ignoring row order. -/
noncomputable def GroupByBoolAndBagRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName outName : ColName)
    [FindCol RowSchema boolName Bool]
    (db : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := outName, type := Bool }])) :
    Prop :=
  (groupByBoolAndRows key boolName outName db).Perm out

/-- Running an arbitrary workload prefix to obtain `D`, then running the
`groupByBoolAndOp` operator, satisfies the group-by/bool-and bag relation
between `D` and the operator output. -/
theorem group_by_bool_and_bagRel
    {In : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline In (Database RowSchema))
    (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName outName : ColName)
    [FindCol RowSchema boolName Bool] :
    let D : Database RowSchema := runPipeline pre input
    let out :=
      runPipeline (pre +++ groupByBoolAndOp key boolName outName) input
    GroupByBoolAndBagRel key boolName outName D out := by
  intro D out
  simp [GroupByBoolAndBagRel, groupByBoolAndRows, groupByBoolAndOp,
    D, out, runPipeline_append, runPipeline, runDFOp, runExpr]

end LeanDBProof
