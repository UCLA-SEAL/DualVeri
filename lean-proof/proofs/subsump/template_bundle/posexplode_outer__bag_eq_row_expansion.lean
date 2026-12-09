import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

noncomputable section

abbrev PosexplodeOuterSuffix (posName colName : ColName)
    (elemType : Type) : Schema :=
  [{ name := posName, type := ℕ }, { name := colName, type := elemType }]

abbrev PosexplodeOuterSchema (idSchema : Schema)
    (posName colName : ColName) (elemType : Type) : Schema :=
  idSchema ⊕ PosexplodeOuterSuffix posName colName elemType

def posexplodeOuterRows {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) (row : Row RowSchema) :
    Database (PosexplodeOuterSchema idSchema posName colName elemType) :=
  match runExpr extractId row with
  | none => []
  | some idRow =>
    match runExpr extractArray row with
    | some (elem :: rest) =>
      List.map
        (fun x =>
          match x with
          | (e, pos) =>
            Row.append idSchema
              (PosexplodeOuterSuffix posName colName elemType)
              idRow (some pos, e, ()))
        (elem :: rest).zipIdx
    | _ =>
      [Row.append idSchema
        (PosexplodeOuterSuffix posName colName elemType)
        idRow (none, none, ())]

def posexplodeOuterExpansionRel {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) :
    Database RowSchema →
      Database (PosexplodeOuterSchema idSchema posName colName elemType) → Prop :=
  fun input output =>
    List.Perm output
      (input.flatMap
        (posexplodeOuterRows extractId extractArray posName colName))

def posexplodeOuterSubsumpSpec {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (PosexplodeOuterSchema idSchema posName colName elemType)) :=
  { op := Pipeline.consOp
      (DFOp.posexplodeOuter extractId extractArray posName colName)
      Pipeline.nil
    rel := posexplodeOuterExpansionRel extractId extractArray posName colName
    inv := by
      intro d
      exact List.Perm.rfl }

theorem posexplode_outer_pipeline_bag {PreInput : Type}
    {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    posexplodeOuterExpansionRel extractId extractArray posName colName
      (runPipeline pre input)
      (runPipeline
        (pre +++ (posexplodeOuterSubsumpSpec
          extractId extractArray posName colName).op)
        input) := by
  exact (posexplodeOuterSubsumpSpec
    extractId extractArray posName colName).replace pre input

end

end LeanDBProof
