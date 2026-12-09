import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof
namespace PropertySkeleton
namespace Bundle

def aggCountIfSchema (countName : ColName) : Schema :=
  [{ name := countName, type := Nat }]

def aggCountIfOp {RowSchema : Schema} (countName boolName : ColName)
    [FindCol RowSchema boolName Bool] :
    Pipeline (Database RowSchema) (Database (aggCountIfSchema countName)) :=
  Pipeline.consOp
    (DFOp.aggAll
      (Expr.consRow countName (Expr.countIf boolName) Expr.nilRow))
    Pipeline.nil

def aggCountIfRel {RowSchema : Schema} (countName boolName : ColName)
    [FindCol RowSchema boolName Bool] :
    Database RowSchema → Database (aggCountIfSchema countName) → Prop :=
  fun d out =>
    List.Perm out
      [((runExpr (Expr.countIf boolName) d), ())]

def aggCountIfSpec {RowSchema : Schema} (countName boolName : ColName)
    [FindCol RowSchema boolName Bool] :
    SubsumpSpec (.flat RowSchema) (Database (aggCountIfSchema countName)) where
  op := aggCountIfOp countName boolName
  rel := aggCountIfRel countName boolName
  inv := by
    intro d
    unfold aggCountIfRel aggCountIfOp
    exact List.Perm.refl _

theorem aggCountIf_replace {PreInput : Type} {RowSchema : Schema}
    (countName boolName : ColName) [FindCol RowSchema boolName Bool]
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    aggCountIfRel countName boolName (runPipeline pre input)
      (runPipeline (pre +++ (aggCountIfOp countName boolName)) input) := by
  exact (aggCountIfSpec countName boolName).replace pre input

end Bundle
end PropertySkeleton
end LeanDBProof
