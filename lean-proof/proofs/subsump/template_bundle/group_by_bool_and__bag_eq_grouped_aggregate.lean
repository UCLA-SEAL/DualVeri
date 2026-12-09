import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof
namespace PropertySkeleton.Bundle

open List

noncomputable def groupByBoolAndAgg {RowSchema : Schema}
    (boolName aggName : ColName) [FindCol RowSchema boolName Bool] :
    Expr (Database RowSchema) (Row [{ name := aggName, type := Bool }]) :=
  Expr.consRow aggName (Expr.boolAnd boolName) Expr.nilRow

noncomputable def groupByBoolAndOp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName aggName : ColName) [FindCol RowSchema boolName Bool] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := Bool }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (groupByBoolAndAgg boolName aggName))
      Pipeline.nil)

noncomputable def groupByBoolAndRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName aggName : ColName) [FindCol RowSchema boolName Bool]
    (d : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := aggName, type := Bool }])) : Prop :=
  List.Perm out
    (List.filterMap
      (fun pair =>
        Option.map
          (fun aggRow =>
            Row.append KeySchema [{ name := aggName, type := Bool }] pair.key aggRow)
          (runExpr (groupByBoolAndAgg boolName aggName) pair.subDB))
      (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema)) d))

noncomputable def groupByBoolAndSpec {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName aggName : ColName) [FindCol RowSchema boolName Bool] :
    SubsumpSpec (.flat RowSchema)
      (Database (KeySchema ⊕ [{ name := aggName, type := Bool }])) where
  op := groupByBoolAndOp key boolName aggName
  rel := groupByBoolAndRel key boolName aggName
  inv := by
    intro d
    unfold groupByBoolAndRel groupByBoolAndOp
    simp [runPipeline, runDFOp]

theorem group_by_bool_and_bag {PreInput : Type}
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (boolName aggName : ColName) [FindCol RowSchema boolName Bool]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    groupByBoolAndRel key boolName aggName (runPipeline pre input)
      (runPipeline (pre +++ (groupByBoolAndSpec key boolName aggName).op)
        input) :=
  (groupByBoolAndSpec key boolName aggName).replace pre input

end PropertySkeleton.Bundle
end LeanDBProof
