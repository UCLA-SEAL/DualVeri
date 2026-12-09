import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- The aggregate row for `group_by_min`: one column containing the framework's
minimum aggregate for `valueName`, including its built-in null convention. -/
def groupByMinAggExpr {RowSchema : Schema} (valueName outName : ColName)
    {α : Type} [LinearOrder α] [FindCol RowSchema valueName α] :
    Expr (Database RowSchema) (Row [{ name := outName, type := α }]) :=
  Expr.consRow outName (Expr.min valueName) Expr.nilRow

/-- The genuine group-by-min workload suffix: Spark `groupBy` followed by `min`. -/
def groupByMinSuffix {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName outName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema valueName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := outName, type := α }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByMinAggExpr valueName outName))
      Pipeline.nil)

/-- The bag expected from `group_by_min`: one row per distinct grouping key,
where the row appends that key to the minimum aggregate of its input group. -/
noncomputable def groupByMinExpected {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName outName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema valueName α] (db : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := outName, type := α }]) :=
  (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db).filterMap
    (fun pair =>
      Option.map
        (fun aggRow =>
          Row.append KeySchema [{ name := outName, type := α }] pair.key aggRow)
        (runExpr (groupByMinAggExpr valueName outName) pair.subDB))

/-- Bag relation for group-by-min, comparing output rows as a multiset. -/
noncomputable def GroupByMinBagRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName outName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema valueName α] (inputRows : Database RowSchema)
    (outputRows : Database (KeySchema ⊕ [{ name := outName, type := α }])) :
    Prop :=
  outputRows.Perm (groupByMinExpected key valueName outName inputRows)

/-- After any workload prefix, running `group_by_min` produces the bag with one
row per distinct grouping key and that group's minimum non-null value. -/
theorem group_by_min_bagRel_after_prefix {In : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName outName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema valueName α] :
    GroupByMinBagRel key valueName outName (runPipeline pref input)
      (runPipeline (pref +++ groupByMinSuffix key valueName outName) input) := by
  unfold GroupByMinBagRel groupByMinExpected groupByMinSuffix
  rw [runPipeline_append]
  rfl

end LeanDBProof
