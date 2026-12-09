import LeanDBProof.Basic

open LeanDBProof

namespace LeanDBProof

theorem explode_expands_after_prefix
    {In : Type} {RowSchema idSchema : Schema} {elemType : Type}
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (colName : ColName) :
    let D := runPipeline pref input
    List.Perm
      (runDFOp (DFOp.explode extractId extractArray colName) D)
      (D.flatMap fun row =>
        match runExpr extractId row, runExpr extractArray row with
        | some idRow, some elems =>
            elems.map fun elem =>
              Row.append idSchema [{ name := colName, type := elemType }]
                idRow (elem, ())
        | _, _ => []) := by
  unfold runDFOp
  exact List.Perm.rfl

end LeanDBProof
