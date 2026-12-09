import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace AggProductProof

noncomputable section

abbrev ProductSchema (outCol : ColName) (α : Type) : Schema :=
  [{ name := outCol, type := α }]

abbrev productAggExpr {S : Schema} (inCol outCol : ColName) (α : Type)
    [CommMonoid α] [FindCol S inCol α] :
    Expr (Database S) (Row (ProductSchema outCol α)) :=
  Expr.consRow outCol
    (Expr.product inCol : Expr (Database S) α)
    Expr.nilRow

abbrev productAggOp {S : Schema} (inCol outCol : ColName) (α : Type)
    [CommMonoid α] [FindCol S inCol α] :
    Pipeline (Database S) (Database (ProductSchema outCol α)) :=
  Pipeline.consOp (DFOp.aggAll (productAggExpr (S := S) inCol outCol α))
    Pipeline.nil

abbrev productAggRel {S : Schema} (inCol outCol : ColName) (α : Type)
    [CommMonoid α] [FindCol S inCol α]
    (d : Database S) (out : Database (ProductSchema outCol α)) : Prop :=
  List.Perm out [((runExpr (productAggExpr (S := S) inCol outCol α) d).getD
      (Row.allNull (ProductSchema outCol α)))]

def aggProductSubsumpSpec {S : Schema} (inCol outCol : ColName) (α : Type)
    [CommMonoid α] [FindCol S inCol α] :
    SubsumpSpec (.flat S) (Database (ProductSchema outCol α)) where
  op := productAggOp (S := S) inCol outCol α
  rel := productAggRel (S := S) inCol outCol α
  inv := by
    intro d
    simp [productAggRel, productAggExpr, runPipeline, runDFOp]

theorem agg_product_prefix_exactly_one
    {S : Schema} {inCol outCol : ColName} {α : Type}
    [CommMonoid α] [FindCol S inCol α]
    {PreInput : Type} (pre : Pipeline PreInput (Database S)) (input : PreInput) :
    productAggRel (S := S) inCol outCol α
      (runPipeline pre input)
      (runPipeline (pre +++ (aggProductSubsumpSpec (S := S)
        inCol outCol α).op) input) := by
  exact (aggProductSubsumpSpec (S := S) inCol outCol α).replace pre input

end

end AggProductProof
