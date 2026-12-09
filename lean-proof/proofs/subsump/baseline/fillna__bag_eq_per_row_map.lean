import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

/-- The row-wise transform performed by `fillna`: replace a null cell in
    the selected column by `fillValue`, leaving non-null cells unchanged. -/
def fillnaRowTransform {S : Schema} (name : ColName) {α : Type}
    [FindCol S name α] (fillValue : α) : Row S → Row S :=
  fun row =>
    Row.transformAtCol
      (FindCol.proof (RowSchema := S) (name := name) (ColType := α))
      (fun cell => some (cell.getD fillValue)) row

/-- Bag relation for `fillna`: the output is exactly the input multiset
    after applying the fixed row-wise `fillna` transform. -/
def FillnaBagRel {S : Schema} (name : ColName) {α : Type}
    [FindCol S name α] (fillValue : α)
    (input output : Database S) : Prop :=
  List.Perm output (input.map (fillnaRowTransform name fillValue))

theorem fillna_prefix_bagRel
    {In : Type} {S : Schema}
    (pref : Pipeline In (Database S)) (input : In)
    (name : ColName) {α : Type} [FindCol S name α]
    (fillValue : α) :
    let D : Database S := runPipeline pref input
    FillnaBagRel name fillValue D
      (runPipeline
        (pref +++ Pipeline.consOp
          (DFOp.fillna (RowSchema := S) name fillValue) Pipeline.nil)
        input) := by
  dsimp only [FillnaBagRel, fillnaRowTransform]
  rw [runPipeline_append]
  rfl

end LeanDBProof
