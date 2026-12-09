import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- The per-input-row expansion performed by `explodeOuter`. -/
noncomputable def explodeOuterRows {RowSchema idSchema : Schema} {elemType : Type}
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) (row : Row RowSchema) :
    Database (idSchema ⊕ [{ name := colName, type := elemType }]) :=
  match runExpr extractId row with
  | none => []
  | some idRow =>
    match runExpr extractArray row with
    | some (elem :: rest) =>
      List.map
        (fun e =>
          Row.append idSchema [{ name := colName, type := elemType }]
            idRow (e, ()))
        (elem :: rest)
    | _ =>
      [Row.append idSchema [{ name := colName, type := elemType }]
        idRow (none, ())]

/-- `explodeOuter` produces exactly the bag obtained by expanding each input row.
The prefix is arbitrary: after it is run, the operator's output is the
`flatMap` of the Spark-style outer explosion of every row. -/
theorem explodeOuter_pipeline_bag {In : Type}
    {RowSchema idSchema : Schema} {elemType : Type}
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) :
    List.Perm
      (runPipeline
        (pref +++ Pipeline.consOp
          (DFOp.explodeOuter extractId extractArray colName)
          Pipeline.nil) input)
      (List.flatMap (explodeOuterRows extractId extractArray colName)
        (runPipeline pref input)) := by
  rw [runPipeline_append]
  exact List.Perm.refl _

end LeanDBProof
