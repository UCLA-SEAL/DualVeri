import LeanDBProof.Basic

namespace LeanDBProof

noncomputable section

theorem agg_avg_exactly_one_row
    {Input : Type} {RowSchema : Schema}
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (inName outName : ColName) {α : Type} [Field α]
    [inst : FindCol RowSchema inName α] :
    let D := runPipeline pre input
    let values := Database.skipNullColumn D inst.proof
    let out : Database [{ name := outName, type := α }] :=
      runDFOp (DFOp.aggAll
        (Expr.consRow outName (Expr.avg inName) Expr.nilRow)) D
    List.Perm out [(if values.length = 0 then none
      else some (values.sum / (values.length : α)), ())] := by
  simp [runDFOp, runExpr]

end

end LeanDBProof
