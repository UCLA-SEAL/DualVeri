import LeanDBProof.Basic
import LeanDBProof.Lemma

open LeanDBProof

namespace LeanDBProof

abbrev SumSchema (aggName : ColName) (α : Type) : Schema :=
  [{ name := aggName, type := α }]

noncomputable def groupBySumAgg
    {RowSchema : Schema} {α : Type} [AddCommMonoid α]
    (valueName aggName : ColName)
    (finder : FindCol RowSchema valueName α) :
    Expr (Database RowSchema) (Row (SumSchema aggName α)) :=
  letI := finder
  Expr.consRow aggName
    (Expr.sum (RowSchema := RowSchema) (α := α) valueName)
    Expr.nilRow

noncomputable def groupBySumExpected
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {α : Type} [AddCommMonoid α]
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName)
    (finder : FindCol RowSchema valueName α)
    (db : Database RowSchema) : Database (KeySchema ⊕ SumSchema aggName α) :=
  (Database.groupBy
      (fun row => (runExpr keyExpr row).getD (Row.allNull KeySchema)) db).map
    (fun pair =>
      Row.append KeySchema (SumSchema aggName α) pair.key
        (some (pair.subDB.skipNullColumn finder.proof).sum, ()))

noncomputable def groupBySumOp
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {α : Type} [AddCommMonoid α]
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName)
    (finder : FindCol RowSchema valueName α) :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ SumSchema aggName α)) :=
  .consOp (DFOp.groupBy keyExpr)
    (.consOp (DFOp.agg (groupBySumAgg valueName aggName finder)) .nil)

def GroupBySumRel
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {α : Type} [AddCommMonoid α]
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName)
    (finder : FindCol RowSchema valueName α)
    (input : Database RowSchema)
    (output : Database (KeySchema ⊕ SumSchema aggName α)) : Prop :=
  output.Perm (groupBySumExpected keyExpr valueName aggName finder input)

theorem group_by_sum_after_prefix
    {InputSchema RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {α : Type} [AddCommMonoid α]
    (pre : Pipeline (Database InputSchema) (Database RowSchema))
    (input : Database InputSchema)
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName)
    (finder : FindCol RowSchema valueName α) :
    let D := runPipeline pre input
    GroupBySumRel keyExpr valueName aggName finder D
      (runPipeline (groupBySumOp keyExpr valueName aggName finder) D) := by
  intro D
  unfold GroupBySumRel groupBySumOp groupBySumExpected groupBySumAgg
  simp [runPipeline, runDFOp, runExpr, Database.skipNullColumn]

theorem group_by_sum_after_prefix_append
    {InputSchema RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {α : Type} [AddCommMonoid α]
    (pre : Pipeline (Database InputSchema) (Database RowSchema))
    (input : Database InputSchema)
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (valueName aggName : ColName)
    (finder : FindCol RowSchema valueName α) :
    let D := runPipeline pre input
    GroupBySumRel keyExpr valueName aggName finder D
      (runPipeline (pre +++ groupBySumOp keyExpr valueName aggName finder)
        input) := by
  intro D
  rw [runPipeline_append]
  exact group_by_sum_after_prefix pre input keyExpr valueName aggName finder

end LeanDBProof
