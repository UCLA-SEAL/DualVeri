import LeanDBProof.Basic

open LeanDBProof

namespace LeanDBProof

noncomputable def collectSetAgg {S : Schema}
    (valueName aggName : ColName) {α : Type}
    [DecidableEq α] [FindCol S valueName α] :
    Expr (Database S) (Row [{ name := aggName, type := List α }]) :=
  Expr.consRow aggName (Expr.collectSet valueName) Expr.nilRow

noncomputable def groupByCollectSetOp {S K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row S) (Row K)) (valueName aggName : ColName)
    {α : Type} [DecidableEq α] [FindCol S valueName α] :
    Pipeline (Database S)
      (Database (K ⊕ [{ name := aggName, type := List α }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (collectSetAgg valueName aggName))
      Pipeline.nil)

noncomputable def groupByCollectSetExpected {S K : Schema}
    [DecidableEq (Row K)] (key : Expr (Row S) (Row K))
    (valueName aggName : ColName) {α : Type} [DecidableEq α]
    [FindCol S valueName α] (db : Database S) :
    Database (K ⊕ [{ name := aggName, type := List α }]) :=
  (Database.groupBy (fun row => (runExpr key row).getD (Row.allNull K)) db).map
    (fun pair =>
      Row.append K [{ name := aggName, type := List α }] pair.key
        (some ((Database.skipNullColumn (name := valueName) pair.subDB
          (FindCol.proof (name := valueName))).eraseDups), ()))

def GroupByCollectSetBagRel {S K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row S) (Row K)) (valueName aggName : ColName)
    {α : Type} [DecidableEq α] [FindCol S valueName α]
    (db : Database S)
    (out : Database (K ⊕ [{ name := aggName, type := List α }])) : Prop :=
  out.Perm (groupByCollectSetExpected key valueName aggName db)

theorem group_by_collect_set_prefix_bagRel {In : Type}
    {S K : Schema} [DecidableEq (Row K)]
    (pref : Pipeline In (Database S)) (input : In)
    (key : Expr (Row S) (Row K)) (valueName aggName : ColName)
    {α : Type} [DecidableEq α] [FindCol S valueName α] :
    let db := runPipeline pref input
    GroupByCollectSetBagRel key valueName aggName db
      (runPipeline (groupByCollectSetOp key valueName aggName) db) := by
  intro db
  unfold GroupByCollectSetBagRel groupByCollectSetOp groupByCollectSetExpected
  simp [collectSetAgg, runPipeline, runDFOp, runExpr, Database.skipNullColumn]

end LeanDBProof
