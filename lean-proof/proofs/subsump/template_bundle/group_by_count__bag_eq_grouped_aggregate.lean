import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

noncomputable section

def groupByCountAgg (RowSchema : Schema) (countName : ColName) :
    Expr (Database RowSchema) (Row [{ name := countName, type := ℕ }]) :=
  Expr.consRow countName Expr.countAll Expr.nilRow

def groupByCountOp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName) :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByCountAgg RowSchema countName))
      Pipeline.nil)

def groupByCountExpected {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName)
    (d : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := countName, type := ℕ }]) :=
  (Database.groupBy
    (fun row => (runExpr key row).getD (Row.allNull KeySchema)) d).map
    (fun pair =>
      Row.append KeySchema [{ name := countName, type := ℕ }]
        pair.key (some pair.subDB.length, ()))

def GroupByCountRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName)
    (d : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) : Prop :=
  List.Perm out (groupByCountExpected key countName d)

theorem groupByCount_inv {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName) :
    ∀ d, GroupByCountRel key countName d
      (runPipeline (groupByCountOp key countName) d) := by
  intro d
  unfold GroupByCountRel groupByCountOp groupByCountExpected groupByCountAgg
  simp [runPipeline, runDFOp, runExpr]

def groupByCountSpec {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName) :
    SubsumpSpec (.flat RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) where
  op := groupByCountOp key countName
  rel := GroupByCountRel key countName
  inv := groupByCount_inv key countName

theorem group_by_count_bag {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName : ColName)
    {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    GroupByCountRel key countName (runPipeline pre input)
      (runPipeline (pre +++ (groupByCountSpec key countName).op) input) :=
  (groupByCountSpec key countName).replace pre input

end

end LeanDBProof
