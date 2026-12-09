import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable section

def inlineExpanded
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema)
      (List (Option (Row StructSchema)))) :
    Database RowSchema → Database (idSchema ⊕ StructSchema) :=
  fun db =>
    db.flatMap fun row =>
      match runExpr extractId row, runExpr extractArray row with
      | some idRow, some elems =>
          elems.map fun elem =>
            Row.append idSchema StructSchema idRow
              (elem.getD (Row.allNull StructSchema))
      | _, _ => []

def inlineBagRel
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema)
      (List (Option (Row StructSchema))))
    (db : Database RowSchema)
    (out : Database (idSchema ⊕ StructSchema)) : Prop :=
  List.Perm (inlineExpanded extractId extractArray db) out

def inlineOp
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema)
      (List (Option (Row StructSchema)))) :
    Pipeline (Database RowSchema) (Database (idSchema ⊕ StructSchema)) :=
  Pipeline.consOp (DFOp.inline extractId extractArray) Pipeline.nil

def inlineSubsumpSpec
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema)
      (List (Option (Row StructSchema)))) :
    SubsumpSpec (.flat RowSchema) (Database (idSchema ⊕ StructSchema)) :=
  { op := inlineOp extractId extractArray
    rel := inlineBagRel extractId extractArray
    inv := by
      intro d
      exact List.Perm.refl _ }

theorem inline_pipeline_bagRel
    {PreInput : Type} {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema)
      (List (Option (Row StructSchema))))
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    inlineBagRel extractId extractArray
      (runPipeline pre input)
      (runPipeline (pre +++ inlineOp extractId extractArray) input) :=
  (inlineSubsumpSpec extractId extractArray).replace pre input

end

end LeanDBProof
