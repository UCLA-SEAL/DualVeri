import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

abbrev SumDistinctSchema (aggName : ColName) (α : Type) : Schema :=
  [{ name := aggName, type := α }]

noncomputable def groupBySumDistinctRows {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {α : Type} [AddCommMonoid α]
    [DecidableEq α] [FindCol RowSchema valueName α]
    (db : Database RowSchema) :
    Database (KeySchema ⊕ SumDistinctSchema aggName α) :=
  List.filterMap
    (fun pair =>
      Option.map
        (fun aggRow => Row.append KeySchema (SumDistinctSchema aggName α)
          pair.key aggRow)
        (runExpr
          (Expr.consRow aggName (Expr.sumDistinct valueName) Expr.nilRow)
          pair.subDB))
    (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db)

noncomputable def groupBySumDistinctPipeline {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {α : Type} [AddCommMonoid α]
    [DecidableEq α] [FindCol RowSchema valueName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ SumDistinctSchema aggName α)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp
      (DFOp.agg
        (Expr.consRow aggName (Expr.sumDistinct valueName) Expr.nilRow))
      Pipeline.nil)

theorem group_by_sum_distinct_bag_relation {In : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (pre : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {α : Type} [AddCommMonoid α]
    [DecidableEq α] [FindCol RowSchema valueName α] :
    (runPipeline
      (pre +++ groupBySumDistinctPipeline key valueName aggName) input).Perm
      (groupBySumDistinctRows key valueName aggName
        (runPipeline pre input)) := by
  rw [runPipeline_append]
  simp [groupBySumDistinctPipeline, groupBySumDistinctRows, runPipeline, runDFOp]

end LeanDBProof
