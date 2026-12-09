import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline
import LeanDBProof.Lemma.GroupBy

open LeanDBProof

namespace LeanDBProof

def group_by_collect_list
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {ColType : Type}
    [FindCol RowSchema valueName ColType] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := List ColType }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp
      (DFOp.agg
        (Expr.consRow aggName (Expr.collectList valueName) Expr.nilRow))
      Pipeline.nil)

def GroupByCollectListBagRel
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {ColType : Type}
    [finder : FindCol RowSchema valueName ColType]
    (D : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := aggName, type := List ColType }])) :
    Prop :=
  out.Perm
    ((Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema)) D).map
      (fun pair =>
        Row.append KeySchema [{ name := aggName, type := List ColType }]
          pair.key
          (some (pair.subDB.skipNullColumn
            (@FindCol.proof RowSchema valueName ColType finder)), ())))

private theorem group_by_collect_list_bagRel_on_db
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {valueName aggName : ColName} {ColType : Type}
    [finder : FindCol RowSchema valueName ColType]
    (D : Database RowSchema)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    GroupByCollectListBagRel key valueName aggName D
      (runDFOp
        (DFOp.agg
          (Expr.consRow aggName (Expr.collectList valueName) Expr.nilRow))
        (runDFOp (DFOp.groupBy key) D)) := by
  simp [GroupByCollectListBagRel, runDFOp, runExpr,
    Database.skipNullColumn_eq]

theorem group_by_collect_list_bagRel
    {In : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    {valueName aggName : ColName} {ColType : Type}
    [finder : FindCol RowSchema valueName ColType]
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    GroupByCollectListBagRel key valueName aggName (runPipeline pref input)
      (runPipeline
        (pref +++ group_by_collect_list key valueName aggName) input) := by
  rw [runPipeline_append]
  change GroupByCollectListBagRel key valueName aggName (runPipeline pref input)
    (runDFOp
      (DFOp.agg
        (Expr.consRow aggName (Expr.collectList valueName) Expr.nilRow))
      (runDFOp (DFOp.groupBy key) (runPipeline pref input)))
  exact group_by_collect_list_bagRel_on_db (runPipeline pref input) key

end LeanDBProof
