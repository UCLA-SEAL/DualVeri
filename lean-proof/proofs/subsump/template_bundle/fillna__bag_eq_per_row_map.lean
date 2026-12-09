import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof
namespace PropertySkeleton
namespace Bundle

def fillnaRowTransform {RowSchema : Schema} (name : ColName) {α : Type}
    [FindCol RowSchema name α] (fillValue : α) :
    Row RowSchema → Row RowSchema :=
  Row.transformAtCol (FindCol.proof : ColumnRef RowSchema name α)
    (fun cell => some (cell.getD fillValue))

def fillnaPipeline {RowSchema : Schema} (name : ColName) {α : Type}
    [FindCol RowSchema name α] (fillValue : α) :
    Pipeline (Database RowSchema) (Database RowSchema) :=
  .consOp (DFOp.fillna (RowSchema := RowSchema) name fillValue) .nil

def FillnaBagRel {RowSchema : Schema} (name : ColName) {α : Type}
    [FindCol RowSchema name α] (fillValue : α)
    (input output : Database RowSchema) : Prop :=
  output.Perm (input.map (fillnaRowTransform name fillValue))

def fillnaSubsumpSpec {RowSchema : Schema} (name : ColName) {α : Type}
    [FindCol RowSchema name α] (fillValue : α) :
    SubsumpSpec (DataKind.flat RowSchema) (Database RowSchema) where
  op := fillnaPipeline name fillValue
  rel := FillnaBagRel name fillValue
  inv := by
    intro d
    simp [fillnaPipeline, FillnaBagRel, runPipeline, runDFOp,
      fillnaRowTransform]

theorem fillna_prefix_bag_rel {PreInput : Type} {RowSchema : Schema}
    (name : ColName) {α : Type} [FindCol RowSchema name α]
    (fillValue : α) (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    FillnaBagRel name fillValue
      (runPipeline pre input)
      (runPipeline (pre +++ fillnaPipeline name fillValue) input) :=
  (fillnaSubsumpSpec (RowSchema := RowSchema) name fillValue).replace pre input

end Bundle
end PropertySkeleton
end LeanDBProof
