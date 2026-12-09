import LeanDBProof.Basic
import LeanDBProof.Lemma

open LeanDBProof

namespace LeanDBProof

noncomputable def countDistinctAgg (RowSchema : Schema)
    (valueName countName : ColName) (Val : Type)
    [DecidableEq Val] [FindCol RowSchema valueName Val] :
    Expr (Database RowSchema) (Row [{ name := countName, type := Nat }]) :=
  Expr.consRow countName (Expr.countDistinct valueName) Expr.nilRow

noncomputable def groupByCountDistinctSuffix
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) (Val : Type)
    [DecidableEq Val] [FindCol RowSchema valueName Val] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := Nat }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp
      (DFOp.agg (countDistinctAgg RowSchema valueName countName Val))
      Pipeline.nil)

noncomputable def groupCountDistinctRows
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) (Val : Type)
    [DecidableEq Val] [FindCol RowSchema valueName Val]
    (db : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := countName, type := Nat }]) :=
  (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).map
    (fun pair =>
      Row.append KeySchema [{ name := countName, type := Nat }]
        pair.key
        (some ((@Database.skipNullColumn RowSchema valueName Val
          pair.subDB FindCol.proof).eraseDups.length), ()))

noncomputable def GroupCountDistinctBagRel
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) (Val : Type)
    [DecidableEq Val] [FindCol RowSchema valueName Val]
    (db : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := countName, type := Nat }])) : Prop :=
  out.Perm (groupCountDistinctRows key valueName countName Val db)

theorem group_by_count_distinct_bagRel
    {In : Type} {RowSchema KeySchema : Schema} (input : In)
    (pref : Pipeline In (Database RowSchema))
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) (Val : Type)
    [DecidableEq Val] [FindCol RowSchema valueName Val] :
    let D : Database RowSchema := runPipeline pref input
    GroupCountDistinctBagRel key valueName countName Val D
      (runPipeline
        (pref +++
          groupByCountDistinctSuffix key valueName countName Val) input) := by
  intro D
  rw [runPipeline_append]
  change (runPipeline (groupByCountDistinctSuffix key valueName countName Val) D).Perm
    (groupCountDistinctRows key valueName countName Val D)
  simp [groupByCountDistinctSuffix, countDistinctAgg, groupCountDistinctRows,
    runPipeline, runDFOp, runExpr, Database.skipNullColumn]

end LeanDBProof
