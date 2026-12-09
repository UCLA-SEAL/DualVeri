import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof
namespace PropertySkeleton
namespace Bundle

noncomputable def posexplodeRows
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) (db : Database RowSchema) :
    Database
      (idSchema ⊕
        [{ name := posName, type := ℕ },
          { name := colName, type := elemType }]) :=
  db.flatMap fun row =>
    match runExpr extractId row, runExpr extractArray row with
    | some idRow, some elems =>
      elems.zipIdx.map fun cellAndPos =>
        Row.append idSchema
          [{ name := posName, type := ℕ },
            { name := colName, type := elemType }]
          idRow (some cellAndPos.2, cellAndPos.1, ())
    | _, _ => []

def posexplodeOp
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) :
    Pipeline (Database RowSchema)
      (Database
        (idSchema ⊕
          [{ name := posName, type := ℕ },
            { name := colName, type := elemType }])) :=
  Pipeline.consOp
    (DFOp.posexplode extractId extractArray posName colName)
    Pipeline.nil

def posexplodeBagRel
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) :
    Database RowSchema →
      Database
        (idSchema ⊕
          [{ name := posName, type := ℕ },
            { name := colName, type := elemType }]) →
        Prop :=
  fun db out => out.Perm
    (posexplodeRows extractId extractArray posName colName db)

noncomputable def posexplodeSubsumpSpec
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database
        (idSchema ⊕
          [{ name := posName, type := ℕ },
            { name := colName, type := elemType }])) where
  op := posexplodeOp extractId extractArray posName colName
  rel := posexplodeBagRel extractId extractArray posName colName
  inv := by
    intro db
    change
      (runDFOp (DFOp.posexplode extractId extractArray posName colName) db).Perm
        (posexplodeRows extractId extractArray posName colName db)
    exact List.Perm.refl _

theorem posexplode_pipeline_bag
    {RowSchema idSchema : Schema} {elemType PreInput : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName)
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    posexplodeBagRel extractId extractArray posName colName
      (runPipeline pre input)
      (runPipeline
        (pre +++ posexplodeOp extractId extractArray posName colName)
        input) := by
  exact (posexplodeSubsumpSpec extractId extractArray posName colName).replace
    pre input

end Bundle
end PropertySkeleton
end LeanDBProof
