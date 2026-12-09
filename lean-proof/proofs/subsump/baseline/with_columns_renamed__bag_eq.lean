import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- Bag relation for `withColumnsRenamed`: every input row is kept, with only
schema names changed by `Row.renameAllFold`; multiplicities are compared by
`List.Perm`, so output order is irrelevant. -/
def WithColumnsRenamedBagRel {RowSchema : Schema}
    (renames : List (ColName × ColName))
    (input : Database RowSchema)
    (output : Database (Schema.renameAllFold renames RowSchema)) : Prop :=
  List.Perm (input.map (Row.renameAllFold renames)) output

theorem withColumnsRenamed_runDFOp_bagRel
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema))
    (input : In) (renames : List (ColName × ColName)) :
    WithColumnsRenamedBagRel renames (runPipeline pref input)
      (runDFOp (DFOp.withColumnsRenamed (RowSchema := RowSchema) renames)
        (runPipeline pref input)) := by
  simp [WithColumnsRenamedBagRel, runDFOp]

theorem withColumnsRenamed_appended_pipeline_bagRel
    {In : Type} {RowSchema : Schema}
    (pref : Pipeline In (Database RowSchema))
    (input : In) (renames : List (ColName × ColName)) :
    WithColumnsRenamedBagRel renames (runPipeline pref input)
      (runPipeline
        (pref +++ Pipeline.consOp
          (DFOp.withColumnsRenamed (RowSchema := RowSchema) renames)
          Pipeline.nil)
        input) := by
  simp [WithColumnsRenamedBagRel, runPipeline_append, runPipeline, runDFOp]

end LeanDBProof
