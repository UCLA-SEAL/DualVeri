import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

noncomputable def unpivotExpandedRows
    {RowSchema idSchema : Schema} {valueType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName) (db : Database RowSchema) :
    Database
      (idSchema ⊕ [{ name := variableName, type := String },
        { name := valueName, type := valueType }]) :=
  db.flatMap fun row =>
    match runExpr extractId row with
    | none => []
    | some idRow =>
        valueCols.map fun lblExpr =>
          Row.append idSchema
            [{ name := variableName, type := String },
              { name := valueName, type := valueType }]
            idRow (some lblExpr.1, runExpr lblExpr.2 row, ())

def UnpivotBagRel {RowSchema idSchema : Schema} {valueType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName) (inputRows : Database RowSchema)
    (outputRows : Database
      (idSchema ⊕ [{ name := variableName, type := String },
        { name := valueName, type := valueType }])) : Prop :=
    outputRows.Perm
      (unpivotExpandedRows extractId valueCols variableName valueName inputRows)

theorem runDFOp_unpivot_bagRel {RowSchema idSchema : Schema}
    {valueType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName) (db : Database RowSchema) :
    UnpivotBagRel extractId valueCols variableName valueName db
      (runDFOp (DFOp.melt extractId valueCols variableName valueName) db) := by
  unfold UnpivotBagRel unpivotExpandedRows
  rfl

theorem runPipeline_unpivot_suffix_bagRel {In : Type}
    {RowSchema idSchema : Schema} {valueType : Type}
    (pfx : Pipeline In (Database RowSchema)) (input : In)
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (valueCols : List (ColName × Expr (Row RowSchema) valueType))
    (variableName valueName : ColName) :
    UnpivotBagRel extractId valueCols variableName valueName
      (runPipeline pfx input)
      (runPipeline
        (pfx +++ Pipeline.consOp
          (DFOp.melt extractId valueCols variableName valueName)
          Pipeline.nil) input) := by
  rw [runPipeline_append]
  exact runDFOp_unpivot_bagRel extractId valueCols variableName
    valueName (runPipeline pfx input)

end LeanDBProof
