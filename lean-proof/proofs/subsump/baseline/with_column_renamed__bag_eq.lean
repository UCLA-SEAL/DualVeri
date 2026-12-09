import LeanDBProof.Lemma.Pipeline

open LeanDBProof

namespace LeanDBProof

/-- After any prefix, `withColumnRenamed` keeps the same rows as a bag.
The right-hand side is the input bag recopied at the renamed schema. -/
theorem withColumnRenamed_prefix_perm
    {In : Type} {S : Schema}
    (pref : Pipeline In (Database S)) (input : In)
    (oldName newName : ColName) :
    let D : Database S := runPipeline pref input
    let op : DFOp (.flat S) (.flat (Schema.renameAll oldName newName S)) :=
      DFOp.withColumnRenamed oldName newName
    let out := runPipeline (pref +++ Pipeline.consOp op Pipeline.nil) input
    List.Perm out (D.map (Row.renameAll oldName newName)) := by
  intro D op out
  simp [out, D, op, runPipeline_append, runPipeline, runDFOp]

end LeanDBProof
