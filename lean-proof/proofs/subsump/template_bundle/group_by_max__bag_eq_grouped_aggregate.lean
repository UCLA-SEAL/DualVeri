import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable def groupByMaxAgg
    {RowSchema : Schema} (aggName valueName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema valueName α] :
    Expr (Database RowSchema) (Row [{ name := aggName, type := α }]) :=
  Expr.consRow aggName (Expr.max valueName) Expr.nilRow

noncomputable def groupByMaxOp
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (aggName valueName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema valueName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := α }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByMaxAgg aggName valueName))
      Pipeline.nil)

noncomputable def GroupByMaxRel
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (aggName valueName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema valueName α]
    (db : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := aggName, type := α }])) : Prop :=
  out.Perm
    ((Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).filterMap
      (fun pair =>
        Option.map
          (fun aggRow =>
            Row.append KeySchema [{ name := aggName, type := α }]
              pair.key aggRow)
          (runExpr (groupByMaxAgg aggName valueName) pair.subDB)))

noncomputable def groupByMaxSpec
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (aggName valueName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema valueName α] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := α }])) where
  op := groupByMaxOp key aggName valueName
  rel := GroupByMaxRel key aggName valueName
  inv := by
    intro d
    unfold GroupByMaxRel groupByMaxOp
    simp [runPipeline, runDFOp]

theorem groupByMax_pipeline_rel
    {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (aggName valueName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema valueName α]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    GroupByMaxRel key aggName valueName (runPipeline pre input)
      (runPipeline (pre +++ (groupByMaxSpec key aggName valueName).op) input) :=
  (groupByMaxSpec key aggName valueName).replace pre input

end LeanDBProof
