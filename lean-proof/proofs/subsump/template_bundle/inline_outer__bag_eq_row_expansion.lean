import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable section

/-- The per-input-row expansion performed by `inlineOuter`. -/
def inlineOuterExpected
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray :
      Expr (Row RowSchema) (List (Option (Row StructSchema)))) :
    Database RowSchema → Database (idSchema ⊕ StructSchema) :=
  fun db =>
    db.flatMap fun row =>
      match runExpr extractId row with
      | none => []
      | some idRow =>
        match runExpr extractArray row with
        | some (elem :: rest) =>
          (elem :: rest).map fun e =>
            Row.append idSchema StructSchema idRow
              (e.getD (Row.allNull StructSchema))
        | _ =>
          [Row.append idSchema StructSchema idRow
            (Row.allNull StructSchema)]

/-- Bundled bag law for `inlineOuter`. -/
def inlineOuterSubsumpSpec
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray :
      Expr (Row RowSchema) (List (Option (Row StructSchema)))) :
    SubsumpSpec (.flat RowSchema) (Database (idSchema ⊕ StructSchema)) where
  op :=
    Pipeline.consOp (DFOp.inlineOuter extractId extractArray) Pipeline.nil
  rel :=
    fun db out => List.Perm out (inlineOuterExpected extractId extractArray db)
  inv := by
    intro db
    exact List.Perm.refl _

/-- After any prefix, `inlineOuter` outputs exactly the per-row outer inline
expansion as a multiset. -/
theorem inlineOuter_pipeline_bag
    {PreInput : Type}
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray :
      Expr (Row RowSchema) (List (Option (Row StructSchema))))
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    List.Perm
      (runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.inlineOuter extractId extractArray) Pipeline.nil)
        input)
      (inlineOuterExpected extractId extractArray (runPipeline pre input)) := by
  exact (inlineOuterSubsumpSpec extractId extractArray).replace pre input

end

end LeanDBProof
