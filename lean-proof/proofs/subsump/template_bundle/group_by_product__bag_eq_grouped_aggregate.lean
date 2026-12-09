import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

noncomputable def groupByProductAgg
    {RowSchema : Schema} (valueName : ColName) (aggName : ColName)
    {α : Type} [CommMonoid α] [FindCol RowSchema valueName α] :
    Expr (Database RowSchema) (Row [{ name := aggName, type := α }]) :=
  Expr.consRow aggName (Expr.product valueName) Expr.nilRow

noncomputable def groupByProductOp
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName : ColName) (aggName : ColName)
    {α : Type} [CommMonoid α] [FindCol RowSchema valueName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := α }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByProductAgg valueName aggName))
      Pipeline.nil)

noncomputable def groupByProductRows
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName : ColName) (aggName : ColName)
    {α : Type} [CommMonoid α] [FindCol RowSchema valueName α]
    (db : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := aggName, type := α }]) :=
  List.filterMap
    (fun pair =>
      Option.map
        (fun aggRow =>
          Row.append KeySchema [{ name := aggName, type := α }] pair.key aggRow)
        (runExpr (groupByProductAgg valueName aggName) pair.subDB))
    (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db)

noncomputable def GroupByProductRel
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName : ColName) (aggName : ColName)
    {α : Type} [CommMonoid α] [FindCol RowSchema valueName α] :
    Database RowSchema →
      Database (KeySchema ⊕ [{ name := aggName, type := α }]) → Prop :=
  fun db out => List.Perm out (groupByProductRows key valueName aggName db)

noncomputable def groupByProductSpec
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName : ColName) (aggName : ColName)
    {α : Type} [CommMonoid α] [FindCol RowSchema valueName α] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := α }])) where
  op := groupByProductOp key valueName aggName
  rel := GroupByProductRel key valueName aggName
  inv := by
    intro db
    exact List.Perm.refl _

theorem group_by_product_bag
    {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName : ColName) (aggName : ColName)
    {α : Type} [CommMonoid α] [FindCol RowSchema valueName α]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    GroupByProductRel key valueName aggName (runPipeline pre input)
      (runPipeline (pre +++ (groupByProductSpec key valueName aggName).op)
        input) :=
  (groupByProductSpec key valueName aggName).replace pre input

end LeanDBProof