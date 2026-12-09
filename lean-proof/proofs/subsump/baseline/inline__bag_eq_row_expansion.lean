import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

theorem inline_bagRel_after_prefix
    {In : Type} {RowSchema idSchema StructSchema : Schema}
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option (Row StructSchema)))) :
    List.Perm
      (runPipeline
        (pref +++ Pipeline.consOp (DFOp.inline extractId extractArray)
          Pipeline.nil)
        input)
      ((runPipeline pref input).flatMap (fun row =>
        match runExpr extractId row, runExpr extractArray row with
        | some idRow, some elems =>
            elems.map fun elem =>
              Row.append idSchema StructSchema idRow
                (elem.getD (Row.allNull StructSchema))
        | _, _ => [])) := by
  rw [runPipeline_append]
  change List.Perm
    (runDFOp (DFOp.inline extractId extractArray) (runPipeline pref input))
    ((runPipeline pref input).flatMap (fun row =>
      match runExpr extractId row, runExpr extractArray row with
      | some idRow, some elems =>
          elems.map fun elem =>
            Row.append idSchema StructSchema idRow
              (elem.getD (Row.allNull StructSchema))
      | _, _ => []))
  unfold runDFOp
  exact List.Perm.refl _

end LeanDBProof
