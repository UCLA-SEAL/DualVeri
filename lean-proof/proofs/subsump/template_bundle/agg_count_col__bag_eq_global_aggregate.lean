import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace AggCountCol

variable {S : Schema} (col outName : ColName) {α : Type}
variable [FindCol S col α]

abbrev CountSchema : Schema := [{ name := outName, type := ℕ }]

def countAggExpr : Expr (Database S) (Row (CountSchema outName)) :=
  Expr.consRow outName (Expr.count (RowSchema := S) col) Expr.nilRow

def countRow (db : Database S) : Row (CountSchema outName) :=
  (some (db.skipNullColumn (FindCol.proof (RowSchema := S) (name := col)
    (ColType := α))).length, ())

def aggCountColRel (db : Database S) (out : Database (CountSchema outName)) : Prop :=
  out.Perm [countRow (S := S) col outName db]

def aggCountColSpec :
    SubsumpSpec (DataKind.flat S) (Database (CountSchema outName)) where
  op := Pipeline.consOp (DFOp.aggAll (countAggExpr (S := S) col outName))
    Pipeline.nil
  rel := aggCountColRel (S := S) col outName
  inv := by
    intro db
    unfold aggCountColRel countRow countAggExpr
    rfl

theorem agg_count_col_pipeline_bagrel {PreInput : Type}
    (pre : Pipeline PreInput (Database S)) (input : PreInput) :
    aggCountColRel (S := S) col outName (runPipeline pre input)
      (runPipeline (pre +++ (aggCountColSpec (S := S) col outName).op) input) := by
  exact (aggCountColSpec (S := S) col outName).replace pre input

end AggCountCol
