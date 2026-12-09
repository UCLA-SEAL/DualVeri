import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

noncomputable def GroupByMaxBagRel
    {RowSchema KeySchema : Schema} {valueName outName : ColName}
    {α : Type} [LinearOrder α] [FindCol RowSchema valueName α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (db : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := outName, type := α }])) : Prop :=
  List.Perm out
    ((Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).map
      (fun group =>
        Row.append KeySchema [{ name := outName, type := α }] group.key
          (List.fold1 (fun x y => max x y)
            (@Database.skipNullColumn RowSchema valueName α group.subDB
              FindCol.proof), ())))

theorem group_by_max_bagRel_after_prefix
    {In : Type} {RowSchema KeySchema : Schema}
    {valueName outName : ColName} {α : Type}
    [LinearOrder α] [FindCol RowSchema valueName α]
    [DecidableEq (Row KeySchema)]
    (input : In) (pref : Pipeline In (Database RowSchema))
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    let db := runPipeline pref input
    GroupByMaxBagRel (valueName := valueName) (outName := outName)
      (α := α) key db
      (runPipeline
        (pref +++
          Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp
              (DFOp.agg
                (Expr.consRow outName (Expr.max valueName) Expr.nilRow))
              Pipeline.nil)) input) := by
  dsimp only
  rw [runPipeline_append]
  simp [GroupByMaxBagRel, runPipeline, runDFOp, runExpr,
    Database.skipNullColumn, List.fold1]

end LeanDBProof
