import LeanDBProof.Basic

open LeanDBProof

namespace LeanDBProof

theorem agg_max_exact_one_output_after_prefix
    {In : Type} {RowSchema : Schema} {valueName outName : ColName}
    {α : Type} [LinearOrder α] [h : FindCol RowSchema valueName α]
    (pref : Pipeline In (Database RowSchema)) (input : In) :
    let D := runPipeline pref input
    List.Perm
      (runDFOp
        (DFOp.aggAll
          (Expr.consRow outName
            (@Expr.max RowSchema valueName α _ h)
            Expr.nilRow))
        D)
      [((List.fold1 (fun x y => max x y)
          (Database.skipNullColumn D
            (@FindCol.proof RowSchema valueName α h)), ()) :
        Row [{ name := outName, type := α }])] := by
  dsimp
  rfl

end LeanDBProof
