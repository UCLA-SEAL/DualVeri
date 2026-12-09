import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

def group_by_count_col
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) :=
  Pipeline.consOp (DFOp.groupBy keyExpr)
    (Pipeline.consOp
      (DFOp.agg
        (Expr.consRow countName (Expr.count valueName) Expr.nilRow))
      Pipeline.nil)

def groupByCountColBagRel
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (keyExpr : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α]
    (input : Database RowSchema)
    (output : Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) : Prop :=
  output.Perm
    ((Database.groupBy
        (fun row => (runExpr keyExpr row).getD (Row.allNull KeySchema))
        input).map
      (fun pair =>
        Row.append KeySchema [{ name := countName, type := ℕ }] pair.key
          (some (pair.subDB.skipNullColumn
            (FindCol.proof (RowSchema := RowSchema) (name := valueName)
              (ColType := α))).length, ())))

theorem run_prefix_group_by_count_col_bagRel
    {In : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    {valueName countName : ColName} {α : Type}
    [FindCol RowSchema valueName α]
    (pre : Pipeline In (Database RowSchema)) (input : In)
    (keyExpr : Expr (Row RowSchema) (Row KeySchema)) :
    groupByCountColBagRel keyExpr valueName countName
      (runPipeline pre input)
      (runPipeline
        (pre +++ group_by_count_col keyExpr valueName countName)
        input) := by
  rw [runPipeline_append]
  unfold group_by_count_col groupByCountColBagRel
  simp [runPipeline, runDFOp, runExpr, Database.skipNullColumn]

end LeanDBProof
