import LeanDBProof.Lemma

open LeanDBProof

namespace LeanDBProof

theorem posexplode_bag_rel_after_prefix
    {In : Type} {RowSchema idSchema : Schema} {elemType : Type}
    (pref : Pipeline In (Database RowSchema)) (input : In)
    (extractId : Expr (Row RowSchema) (Row idSchema))
    (extractArray : Expr (Row RowSchema) (List (Option elemType)))
    (posName colName : ColName) :
    List.Perm
      (runPipeline
        (pref +++
          Pipeline.consOp
            (DFOp.posexplode extractId extractArray posName colName)
            Pipeline.nil)
        input)
      ((runPipeline pref input).flatMap
        (fun row =>
          match runExpr extractId row, runExpr extractArray row with
          | some idRow, some elems =>
            elems.zipIdx.map
              (fun x =>
                match x with
                | (elem, pos) =>
                  Row.append idSchema
                    [{ name := posName, type := ℕ },
                     { name := colName, type := elemType }]
                    idRow (some pos, elem, ()))
          | _, _ => [])) := by
  rw [runPipeline_append]
  exact List.Perm.refl _

end LeanDBProof
