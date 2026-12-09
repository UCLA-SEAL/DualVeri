import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof

abbrev UnpivotOutSchema (idSchema : Schema) (valueType : Type)
    (variableName valueName : ColName) : Schema :=
  idSchema ⊕
    [{ name := variableName, type := String },
      { name := valueName, type := valueType }]

noncomputable def unpivotExpandedRows {RowSchema idSchema : Schema} {valueType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName) :
    Database RowSchema →
      Database (UnpivotOutSchema idSchema valueType variableName valueName) :=
  fun d =>
    List.flatMap
      (fun row =>
        match runExpr extractId row with
        | none => []
        | some idRow =>
          List.map
            (fun lblExpr =>
              Row.append idSchema
                [{ name := variableName, type := String },
                  { name := valueName, type := valueType }]
                idRow (some lblExpr.1, runExpr lblExpr.2 row, ()))
            valueCols)
      d

abbrev unpivotPipeline {RowSchema idSchema : Schema} {valueType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName) :
    Pipeline (Database RowSchema)
      (Database (UnpivotOutSchema idSchema valueType variableName valueName)) :=
  .consOp (DFOp.melt extractId valueCols variableName valueName) .nil

noncomputable def unpivotSubsumpSpec {RowSchema idSchema : Schema}
    {valueType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName) :
    SubsumpSpec (.flat RowSchema)
      (Database (UnpivotOutSchema idSchema valueType variableName valueName)) :=
  { op := unpivotPipeline extractId valueCols variableName valueName
    rel := fun d out =>
      List.Perm out
        (unpivotExpandedRows extractId valueCols variableName valueName d)
    inv := by
      intro d
      dsimp [unpivotPipeline, unpivotExpandedRows, UnpivotOutSchema,
        runPipeline, runDFOp]
      exact List.Perm.refl _
  }

theorem unpivot_bag_replace {PreInput : Type} {RowSchema idSchema : Schema}
    {valueType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName)
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    List.Perm
      (runPipeline
        (pre +++ unpivotPipeline extractId valueCols variableName valueName)
        input)
      (unpivotExpandedRows extractId valueCols variableName valueName
        (runPipeline pre input)) := by
  exact (unpivotSubsumpSpec extractId valueCols variableName valueName).replace pre input

end LeanDBProof
