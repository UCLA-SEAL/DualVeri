import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- Bag relation for `toDF`: rows are copied positionally, with only
column names changed. -/
def ToDFBagRel {S : Schema} (names : List ColName)
    (input : Database S) (output : Database (S.withNames names)) : Prop :=
  (input.map (Row.withNames names)).Perm output

/-- Running an arbitrary prefix and then `DFOp.toDF` preserves all rows as a
multiset, changing only their column names positionally. -/
theorem toDF_bagRel_after_prefix
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (names : List ColName) (arity : names.length = RowSchema.length) :
    let D := runPipeline pref input
    ToDFBagRel names D
      (runPipeline
        (pref +++ Pipeline.consOp (DFOp.toDF names arity) Pipeline.nil)
        input) := by
  dsimp [ToDFBagRel]
  rw [runPipeline_append]
  change ((runPipeline pref input).map (Row.withNames names)).Perm
    ((runPipeline pref input).map (Row.withNames names))
  exact List.Perm.refl _

end LeanDBProof
