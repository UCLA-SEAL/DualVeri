import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof

open PropertySkeleton.Bundle

noncomputable def explodeOuterRows
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) (row : Row RowSchema) :
    List (Row (idSchema ⊕ [{ name := colName, type := elemType }])) :=
  match runExpr extractId row with
  | none => []
  | some idRow =>
      match runExpr extractArray row with
      | some (elem :: rest) =>
          List.map
            (fun e =>
              Row.append idSchema [{ name := colName, type := elemType }]
                idRow (e, ()))
            (elem :: rest)
      | _ =>
          [Row.append idSchema [{ name := colName, type := elemType }]
            idRow (none, ())]

noncomputable def explodeOuterRel
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) :
    Database RowSchema →
      Database (idSchema ⊕ [{ name := colName, type := elemType }]) → Prop :=
  fun d out => out.Perm (d.flatMap (explodeOuterRows extractId extractArray colName))

noncomputable def explodeOuterSubsumpSpec
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (idSchema ⊕ [{ name := colName, type := elemType }])) :=
  { op := .consOp (DFOp.explodeOuter extractId extractArray colName) .nil
    rel := explodeOuterRel extractId extractArray colName
    inv := by
      intro d
      unfold explodeOuterRel explodeOuterRows
      simp only [runPipeline, runDFOp]
      exact List.Perm.refl _ }

theorem explodeOuter_pipeline_bag
    {PreInput : Type} {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    explodeOuterRel extractId extractArray colName (runPipeline pre input)
      (runPipeline
        (pre +++ (explodeOuterSubsumpSpec extractId extractArray colName).op)
        input) :=
  (explodeOuterSubsumpSpec extractId extractArray colName).replace pre input

end LeanDBProof
