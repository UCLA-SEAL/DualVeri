import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace GroupByMedianProof

abbrev MedianSchema (α : Type) (medianName : ColName) : Schema :=
  [{ name := medianName, type := α }]

variable {RowSchema KeySchema : Schema}
variable (key : Expr (Row RowSchema) (Row KeySchema))
variable (valueName medianName : ColName)
variable {α : Type}
variable [Field α] [LinearOrder α]
variable [FindCol RowSchema valueName α]
variable [DecidableEq (Row KeySchema)]

noncomputable def medianAggExpr :
    Expr (Database RowSchema) (Row (MedianSchema α medianName)) :=
  Expr.consRow medianName (Expr.median valueName) Expr.nilRow

noncomputable def groupByMedianOp :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ MedianSchema α medianName)) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp (DFOp.agg (medianAggExpr valueName medianName))
      Pipeline.nil)

noncomputable def groupByMedianRel
    (d : Database RowSchema)
    (out : Database (KeySchema ⊕ MedianSchema α medianName)) : Prop :=
  List.Perm out <|
    (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema)) d).map
      (fun pair =>
        Row.append KeySchema (MedianSchema α medianName) pair.key
          ((runExpr (medianAggExpr (RowSchema := RowSchema) (α := α)
            valueName medianName) pair.subDB).getD
            (Row.allNull (MedianSchema α medianName))))

noncomputable def groupByMedianSpec :
    SubsumpSpec (.flat RowSchema)
      (Database (KeySchema ⊕ MedianSchema α medianName)) where
  op := groupByMedianOp (RowSchema := RowSchema) (KeySchema := KeySchema)
    key valueName medianName
  rel := groupByMedianRel (RowSchema := RowSchema) (KeySchema := KeySchema)
    key valueName medianName
  inv := by
    intro d
    unfold groupByMedianRel groupByMedianOp medianAggExpr
    simp [runPipeline, runDFOp, runExpr]

theorem groupByMedian_pipeline
    {PreInput : Type}
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    groupByMedianRel (RowSchema := RowSchema) (KeySchema := KeySchema)
      key valueName medianName (runPipeline pre input)
      (runPipeline
        (pre +++ groupByMedianOp (RowSchema := RowSchema)
          (KeySchema := KeySchema) key valueName medianName)
        input) := by
  exact (groupByMedianSpec (RowSchema := RowSchema) (KeySchema := KeySchema)
    key valueName medianName).replace pre input

end GroupByMedianProof
