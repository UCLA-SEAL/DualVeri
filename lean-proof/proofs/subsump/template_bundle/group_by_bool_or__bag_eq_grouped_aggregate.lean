import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace GroupByBoolOrProof

abbrev BoolOrAggSchema (aggName : ColName) : Schema :=
  [{ name := aggName, type := Bool }]

noncomputable def groupByBoolOrAgg {R : Schema} (boolCol aggName : ColName)
    [FindCol R boolCol Bool] : Expr (Database R)
      (Row (BoolOrAggSchema aggName)) :=
  Expr.consRow aggName (Expr.boolOr (RowSchema := R) boolCol) Expr.nilRow

noncomputable def groupByBoolOrOp {R K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row R) (Row K)) (boolCol aggName : ColName)
    [FindCol R boolCol Bool] :
    Pipeline (Database R) (Database (K ⊕ BoolOrAggSchema aggName)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (KeySchema := K)
      (groupByBoolOrAgg (R := R) boolCol aggName)) Pipeline.nil)

noncomputable def groupByBoolOrRows {R K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row R) (Row K)) (boolCol aggName : ColName)
    [FindCol R boolCol Bool] (d : Database R) :
    Database (K ⊕ BoolOrAggSchema aggName) :=
  List.filterMap
    (fun pair =>
      Option.map
        (fun aggRow => Row.append K (BoolOrAggSchema aggName) pair.key aggRow)
        (runExpr (groupByBoolOrAgg (R := R) boolCol aggName) pair.subDB))
    (Database.groupBy (fun r => (runExpr key r).getD (Row.allNull K)) d)

def groupByBoolOrRel {R K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row R) (Row K)) (boolCol aggName : ColName)
    [FindCol R boolCol Bool] (d : Database R)
    (out : Database (K ⊕ BoolOrAggSchema aggName)) : Prop :=
  List.Perm out (groupByBoolOrRows (R := R) (K := K) key boolCol aggName d)

noncomputable def groupByBoolOrSpec {R K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row R) (Row K)) (boolCol aggName : ColName)
    [FindCol R boolCol Bool] :
    SubsumpSpec (.flat R) (Database (K ⊕ BoolOrAggSchema aggName)) where
  op := groupByBoolOrOp (R := R) (K := K) key boolCol aggName
  rel := groupByBoolOrRel (R := R) (K := K) key boolCol aggName
  inv := by
    intro d
    simp [groupByBoolOrRel, groupByBoolOrRows, groupByBoolOrOp,
      groupByBoolOrAgg, runPipeline, runDFOp]

theorem groupByBoolOr_pipeline_bag {R K : Schema} [DecidableEq (Row K)]
    (key : Expr (Row R) (Row K)) (boolCol aggName : ColName)
    [FindCol R boolCol Bool] {PreInput : Type}
    (pre : Pipeline PreInput (Database R)) (input : PreInput) :
    groupByBoolOrRel (R := R) (K := K) key boolCol aggName
      (runPipeline pre input)
      (runPipeline (pre +++
        (groupByBoolOrSpec (R := R) (K := K) key boolCol aggName).op)
        input) := by
  exact (groupByBoolOrSpec (R := R) (K := K) key boolCol aggName).replace
    pre input

end GroupByBoolOrProof
