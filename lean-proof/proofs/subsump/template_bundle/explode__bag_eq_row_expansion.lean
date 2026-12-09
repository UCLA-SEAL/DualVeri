import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof
namespace PropertySkeleton.Bundle

noncomputable section

def explodeExpanded
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) (db : Database RowSchema) :
    Database (idSchema ⊕ [{ name := colName, type := elemType }]) :=
  db.flatMap fun row =>
    match runExpr extractId row, runExpr extractArray row with
    | some idRow, some elems =>
        elems.map fun elem =>
          Row.append idSchema [{ name := colName, type := elemType }]
            idRow (elem, ())
    | _, _ => []

def explodeBagRel
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) :
    Database RowSchema →
      Database (idSchema ⊕ [{ name := colName, type := elemType }]) → Prop :=
  fun db out => (explodeExpanded extractId extractArray colName db).Perm out

def explodeSubsumpSpec
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) :
    SubsumpSpec (.flat RowSchema)
      (Database (idSchema ⊕ [{ name := colName, type := elemType }])) where
  op := Pipeline.consOp
    (DFOp.explode extractId extractArray colName)
    Pipeline.nil
  rel := explodeBagRel extractId extractArray colName
  inv := by
    intro d
    exact List.Perm.refl _

theorem explode_pipeline_bag
    {PreInput : Type} {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    explodeBagRel extractId extractArray colName (runPipeline pre input)
      (runPipeline (pre +++ (explodeSubsumpSpec
        extractId extractArray colName).op) input) :=
  (explodeSubsumpSpec extractId extractArray colName).replace pre input

end

end PropertySkeleton.Bundle
end LeanDBProof
