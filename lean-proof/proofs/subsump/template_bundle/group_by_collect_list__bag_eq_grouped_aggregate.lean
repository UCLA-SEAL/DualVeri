import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

abbrev groupByCollectListAggSchema
    (aggName : ColName) (Value : Type) : Schema :=
  [{ name := aggName, type := List Value }]

def groupByCollectListAggExpr
    {RowSchema : Schema} (valueName aggName : ColName) {Value : Type}
    [FindCol RowSchema valueName Value] :
    Expr (Database RowSchema)
      (Row (groupByCollectListAggSchema aggName Value)) :=
  Expr.consRow aggName (Expr.collectList valueName) Expr.nilRow

def groupByCollectListOp
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {Value : Type}
    [FindCol RowSchema valueName Value] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ groupByCollectListAggSchema aggName Value)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp
      (DFOp.agg (groupByCollectListAggExpr valueName aggName))
      Pipeline.nil)

def groupByCollectListRel
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {Value : Type}
    [FindCol RowSchema valueName Value]
    (d : Database RowSchema)
    (out : Database
      (KeySchema ⊕ groupByCollectListAggSchema aggName Value)) : Prop :=
  List.Perm out <|
    List.filterMap
      (fun pair =>
        Option.map
          (fun aggRow =>
            Row.append KeySchema
              (groupByCollectListAggSchema aggName Value) pair.key aggRow)
          (runExpr
            (groupByCollectListAggExpr valueName aggName) pair.subDB))
      (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema)) d)

def groupByCollectListSpec
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {Value : Type}
    [FindCol RowSchema valueName Value] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (KeySchema ⊕ groupByCollectListAggSchema aggName Value)) :=
  { op := groupByCollectListOp key valueName aggName
    rel := groupByCollectListRel key valueName aggName
    inv := by
      intro d
      unfold groupByCollectListRel groupByCollectListOp
      simp [runPipeline, runDFOp] }

theorem group_by_collect_list_bag
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {Value : Type}
    [FindCol RowSchema valueName Value]
    {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    (groupByCollectListSpec key valueName aggName).rel (runPipeline pre input)
      (runPipeline
        (pre +++ (groupByCollectListSpec key valueName aggName).op) input) :=
  (groupByCollectListSpec key valueName aggName).replace pre input

end LeanDBProof
