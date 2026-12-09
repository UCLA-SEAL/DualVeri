import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

namespace GroupBySumBag

noncomputable section

variable {RowSchema KeySchema : Schema}
variable [DecidableEq (Row KeySchema)]
variable {α : Type} [AddCommMonoid α]
variable (key : Expr (Row RowSchema) (Row KeySchema))
variable (valueName sumName : ColName)
variable [FindCol RowSchema valueName α]

def aggSchema : Schema := [{ name := sumName, type := α }]

def aggregator : Expr (Database RowSchema) (Row (aggSchema (α := α) sumName)) :=
  Expr.consRow sumName (Expr.sum valueName) Expr.nilRow

def expected (db : Database RowSchema) :
    Database (KeySchema ⊕ aggSchema (α := α) sumName) :=
  List.filterMap
    (fun pair =>
      Option.map
        (fun aggRow => Row.append KeySchema (aggSchema (α := α) sumName)
          pair.key aggRow)
        (runExpr (aggregator (RowSchema := RowSchema)
          (α := α) valueName sumName) pair.subDB))
    (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) db)

def rel (db : Database RowSchema)
    (out : Database (KeySchema ⊕ aggSchema (α := α) sumName)) : Prop :=
  List.Perm out (expected (RowSchema := RowSchema) (KeySchema := KeySchema)
    (α := α) key valueName sumName db)

def op : Pipeline (Database RowSchema)
    (Database (KeySchema ⊕ aggSchema (α := α) sumName)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (aggregator (RowSchema := RowSchema)
      (α := α) valueName sumName)) Pipeline.nil)

def spec : SubsumpSpec (.flat RowSchema)
    (Database (KeySchema ⊕ aggSchema (α := α) sumName)) where
  op := op (RowSchema := RowSchema) (KeySchema := KeySchema)
    (α := α) key valueName sumName
  rel := rel (RowSchema := RowSchema) (KeySchema := KeySchema)
    (α := α) key valueName sumName
  inv := by
    intro d
    unfold rel expected op aggregator aggSchema
    exact List.Perm.refl _

theorem pipeline_bag {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    rel (RowSchema := RowSchema) (KeySchema := KeySchema) (α := α)
      key valueName sumName (runPipeline pre input)
      (runPipeline
        (pre +++ (spec (RowSchema := RowSchema) (KeySchema := KeySchema)
          (α := α) key valueName sumName).op) input) := by
  exact (spec (RowSchema := RowSchema) (KeySchema := KeySchema)
    (α := α) key valueName sumName).replace pre input

end
end GroupBySumBag
end LeanDBProof
