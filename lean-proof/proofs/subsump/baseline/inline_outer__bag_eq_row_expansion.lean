import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

noncomputable def inlineOuterRows
    {RowSchema idSchema StructSchema : Schema}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option (Row StructSchema))))
    (row : Row RowSchema) : Database (idSchema ⊕ StructSchema) :=
  match runExpr extractId row with
  | none => []
  | some idRow =>
    match runExpr extractArray row with
    | some (elem :: rest) =>
      List.map
        (fun e =>
          Row.append idSchema StructSchema idRow
            (e.getD (Row.allNull StructSchema)))
        (elem :: rest)
    | _ =>
      [Row.append idSchema StructSchema idRow
        (Row.allNull StructSchema)]

theorem inlineOuter_bag_relation_after_prefix
    {In : Type} {RowSchema idSchema StructSchema : Schema}
    (pre : Pipeline In (Database RowSchema))
    (input : In)
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option (Row StructSchema)))) :
    List.Perm
      (runPipeline
        (pre +++ Pipeline.consOp
          (DFOp.inlineOuter extractId extractArray) Pipeline.nil)
        input)
      ((runPipeline pre input).flatMap
        (inlineOuterRows extractId extractArray)) := by
  rw [runPipeline_append]
  exact List.Perm.rfl

end LeanDBProof
