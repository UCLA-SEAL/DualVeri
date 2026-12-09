import LeanDBProof.Basic

open LeanDBProof

namespace LeanDBProof

theorem agg_count_if_prefix_exactly_one
    {In : Type} {S : Schema} (pref : Pipeline In (Database S))
    (input : In) (boolName countName : ColName) [FindCol S boolName Bool] :
    let D : Database S := runPipeline pref input
    List.Perm
      (runDFOp
        (DFOp.aggAll
          (Expr.consRow countName (Expr.countIf boolName) Expr.nilRow)) D)
      [((some (List.countP id
          (D.skipNullColumn (FindCol.proof (name := boolName)))), ()) :
        Row [{ name := countName, type := Nat }])] := by
  intro D
  simp [runDFOp, runExpr, Database.skipNullColumn]

end LeanDBProof
