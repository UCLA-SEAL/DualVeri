import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace AggCountProof

abbrev CountSchema (countName : ColName) : Schema :=
  [{ name := countName, type := ℕ }]

def countRow (countName : ColName) (n : ℕ) : Row (CountSchema countName) :=
  (some n, ())

def aggCountExpr (RowSchema : Schema) (countName : ColName) :
    Expr (Database RowSchema) (Row (CountSchema countName)) :=
  Expr.consRow countName Expr.size Expr.nilRow

def aggCountOp (RowSchema : Schema) (countName : ColName) :
    Pipeline (Database RowSchema) (Database (CountSchema countName)) :=
  Pipeline.consOp (DFOp.aggAll (aggCountExpr RowSchema countName)) Pipeline.nil

def aggCountRel {RowSchema : Schema} (countName : ColName)
    (d : Database RowSchema) (out : Database (CountSchema countName)) : Prop :=
  List.Perm out [countRow countName d.length]

def aggCountSpec (RowSchema : Schema) (countName : ColName) :
    SubsumpSpec (DataKind.flat RowSchema) (Database (CountSchema countName)) where
  op := aggCountOp RowSchema countName
  rel := aggCountRel countName
  inv := by
    intro d
    simp [aggCountRel, aggCountOp, aggCountExpr, countRow,
      runPipeline, runDFOp, runExpr]

theorem agg_count_pipeline_bag {PreInput : Type} {RowSchema : Schema}
    (countName : ColName) (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    aggCountRel countName (runPipeline pre input)
      (runPipeline (pre +++ (aggCountSpec RowSchema countName).op) input) :=
  (aggCountSpec RowSchema countName).replace pre input

end AggCountProof
