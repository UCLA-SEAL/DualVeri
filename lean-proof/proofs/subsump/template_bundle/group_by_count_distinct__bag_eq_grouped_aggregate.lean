import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

abbrev CountDistinctAggSchema (countName : ColName) : Schema :=
  ([{ name := countName, type := ℕ }] : Schema)

variable {RowSchema KeySchema : Schema}

def countDistinctAgg (countName valueName : ColName) {V : Type}
    [DecidableEq V] [FindCol RowSchema valueName V] :
    Expr (Database RowSchema) (Row (CountDistinctAggSchema countName)) :=
  Expr.consRow countName (Expr.countDistinct valueName) Expr.nilRow

def groupByCountDistinctOp [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName valueName : ColName) {V : Type} [DecidableEq V]
    [FindCol RowSchema valueName V] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ CountDistinctAggSchema countName)) :=
  Pipeline.consOp (DFOp.groupBy key) <|
    Pipeline.consOp (DFOp.agg (countDistinctAgg (RowSchema := RowSchema)
      countName valueName)) Pipeline.nil

def groupByCountDistinctRel [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName valueName : ColName) {V : Type} [DecidableEq V]
    [FindCol RowSchema valueName V] (d : Database RowSchema)
    (out : Database (KeySchema ⊕ CountDistinctAggSchema countName)) : Prop :=
  out.Perm (List.filterMap
    (fun pair => Option.map
      (fun aggRow =>
        Row.append KeySchema (CountDistinctAggSchema countName) pair.key aggRow)
      (runExpr (countDistinctAgg (RowSchema := RowSchema) countName valueName)
        pair.subDB))
    (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull KeySchema)) d))

theorem groupByCountDistinct_inv [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName valueName : ColName) {V : Type} [DecidableEq V]
    [FindCol RowSchema valueName V] (d : Database RowSchema) :
    groupByCountDistinctRel (RowSchema := RowSchema) (KeySchema := KeySchema)
      key countName valueName d
      (runPipeline (groupByCountDistinctOp (RowSchema := RowSchema)
        (KeySchema := KeySchema) key countName valueName) d) := by
  simp [groupByCountDistinctRel, groupByCountDistinctOp, countDistinctAgg,
    runPipeline, runDFOp]

def groupByCountDistinctSpec [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName valueName : ColName) {V : Type} [DecidableEq V]
    [FindCol RowSchema valueName V] :
    SubsumpSpec (.flat RowSchema)
      (Database (KeySchema ⊕ CountDistinctAggSchema countName)) where
  op := groupByCountDistinctOp (RowSchema := RowSchema)
    (KeySchema := KeySchema) key countName valueName
  rel := groupByCountDistinctRel (RowSchema := RowSchema)
    (KeySchema := KeySchema) key countName valueName
  inv := groupByCountDistinct_inv (RowSchema := RowSchema)
    (KeySchema := KeySchema) key countName valueName

theorem group_by_count_distinct_bag [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (countName valueName : ColName) {V : Type} [DecidableEq V]
    [FindCol RowSchema valueName V] {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    groupByCountDistinctRel (RowSchema := RowSchema) (KeySchema := KeySchema)
      key countName valueName (runPipeline pre input)
      (runPipeline (pre +++ groupByCountDistinctOp (RowSchema := RowSchema)
        (KeySchema := KeySchema) key countName valueName) input) :=
  (groupByCountDistinctSpec (RowSchema := RowSchema) (KeySchema := KeySchema)
    key countName valueName).replace pre input

end LeanDBProof
