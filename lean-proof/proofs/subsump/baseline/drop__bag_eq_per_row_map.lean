import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

def DropBagRel {RowSchema : Schema} (name : ColName)
    (input : Database RowSchema)
    (output : Database (Schema.dropAll name RowSchema)) : Prop :=
  (input.map (Row.dropAll name)).Perm output

theorem drop_bagRel_execute
    {RowSchema : Schema} (name : ColName) (db : Database RowSchema) :
    DropBagRel name db
      (runDFOp (DFOp.drop (RowSchema := RowSchema) name) db) := by
  dsimp [DropBagRel, runDFOp]
  exact List.Perm.refl _

theorem drop_bagRel_after_prefix
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (name : ColName) :
    DropBagRel name (runPipeline pref input)
      (runDFOp (DFOp.drop (RowSchema := RowSchema) name)
        (runPipeline pref input)) := by
  exact drop_bagRel_execute name (runPipeline pref input)

theorem drop_bagRel_after_prefix_append
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (name : ColName) :
    DropBagRel name (runPipeline pref input)
      (runPipeline
        (pref +++ Pipeline.consOp
          (DFOp.drop (RowSchema := RowSchema) name) Pipeline.nil)
        input) := by
  rw [runPipeline_append]
  exact drop_bagRel_execute name (runPipeline pref input)

end LeanDBProof
