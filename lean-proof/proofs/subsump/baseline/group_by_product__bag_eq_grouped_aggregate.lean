import LeanDBProof.Lemma

namespace LeanDBProof

/-- The aggregate row used by group-by product. -/
def groupByProductAgg {RowSchema : Schema} (valueName aggName : ColName)
    {α : Type} [CommMonoid α] [FindCol RowSchema valueName α] :
    Expr (Database RowSchema) (Row [{ name := aggName, type := α }]) :=
  Expr.consRow aggName (Expr.product (RowSchema := RowSchema) valueName)
    Expr.nilRow

/-- Group by `key`, then aggregate each group with product over `valueName`. -/
def groupByProductPipeline {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {α : Type} [CommMonoid α]
    [FindCol RowSchema valueName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := α }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByProductAgg valueName aggName))
      Pipeline.nil)

/-- The bag relation for group-by product: exactly one output row for each grouped
key, carrying the product of the non-null values in that group's input rows. -/
def GroupByProductBagRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName) {α : Type} [CommMonoid α]
    [FindCol RowSchema valueName α]
    (db : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := aggName, type := α }])) : Prop :=
  out.Perm <|
    (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).map
      (fun pair =>
        Row.append KeySchema [{ name := aggName, type := α }] pair.key
          (some ((pair.subDB.skipNullColumn
            (FindCol.proof : ColumnRef RowSchema valueName α)).prod), ()))

/-- Running an arbitrary prefix to a database `D`, then appending the group-by
product operator, produces a multiset satisfying `GroupByProductBagRel`. -/
theorem group_by_product_prefix_bag_rel {In : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {α : Type} [CommMonoid α]
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema)) (valueName aggName : ColName)
    [FindCol RowSchema valueName α] :
    let D := runPipeline pref input
    GroupByProductBagRel key valueName aggName D
      (runPipeline (pref +++ groupByProductPipeline key valueName aggName)
        input) := by
  dsimp
  rw [runPipeline_append]
  simp [GroupByProductBagRel, groupByProductPipeline, groupByProductAgg,
    runPipeline, runDFOp, runExpr]

end LeanDBProof
