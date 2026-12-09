import LeanDBProof.Basic

namespace LeanDBProof

noncomputable def groupByBoolOrAggExpr
    {RowSchema : Schema} (valueName aggName : ColName)
    [FindCol RowSchema valueName Bool] :
    Expr (Database RowSchema) (Row [{ name := aggName, type := Bool }]) :=
  Expr.consRow aggName (Expr.boolOr valueName) Expr.nilRow

noncomputable def groupByBoolOrAggRow
    {RowSchema : Schema} (valueName aggName : ColName)
    [FindCol RowSchema valueName Bool] (db : Database RowSchema) :
    Row [{ name := aggName, type := Bool }] :=
  (runExpr (Expr.boolOr valueName) db, ())

noncomputable def groupByBoolOrPipeline
    {RowSchema KeySchema : Schema} (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) [DecidableEq (Row KeySchema)]
    [FindCol RowSchema valueName Bool] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := Bool }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByBoolOrAggExpr valueName aggName))
      Pipeline.nil)

noncomputable def groupByBoolOrExpected
    {RowSchema KeySchema : Schema} (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) [DecidableEq (Row KeySchema)]
    [FindCol RowSchema valueName Bool] (db : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := aggName, type := Bool }]) :=
  List.map
    (fun pair =>
      Row.append KeySchema [{ name := aggName, type := Bool }]
        pair.key (groupByBoolOrAggRow valueName aggName pair.subDB))
    (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db)

noncomputable def groupByBoolOrBagRel
    {RowSchema KeySchema : Schema} (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) [DecidableEq (Row KeySchema)]
    [FindCol RowSchema valueName Bool] (db : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := aggName, type := Bool }])) : Prop :=
  List.Perm out (groupByBoolOrExpected key valueName aggName db)

theorem group_by_bool_or_bagRel
    {In : Type} {RowSchema KeySchema : Schema}
    (input : In) (pref : Pipeline In (Database RowSchema))
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) [DecidableEq (Row KeySchema)]
    [FindCol RowSchema valueName Bool] :
    let D : Database RowSchema := runPipeline pref input
    groupByBoolOrBagRel key valueName aggName D
      (runPipeline (groupByBoolOrPipeline key valueName aggName) D) := by
  intro D
  unfold groupByBoolOrBagRel groupByBoolOrExpected groupByBoolOrPipeline
  unfold groupByBoolOrAggExpr groupByBoolOrAggRow
  simp [runPipeline, runDFOp, runExpr]

end LeanDBProof
