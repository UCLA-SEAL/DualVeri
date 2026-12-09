import LeanDBProof.Basic
import LeanDBProof.Lemma

namespace LeanDBProof

noncomputable section

theorem filterMap_some_eq_map {α β : Type} (f : α → β) :
    ∀ xs : List α, List.filterMap (fun x => some (f x)) xs = xs.map f
  | [] => rfl
  | _ :: xs => by simp [filterMap_some_eq_map f xs]

theorem runExpr_medianRow
    {RowSchema : Schema} {α : Type} [Field α] [LinearOrder α]
    (valueName medianName : ColName) [FindCol RowSchema valueName α]
    (db : Database RowSchema) :
    runExpr (Expr.consRow medianName (Expr.median valueName) Expr.nilRow) db =
      some (runExpr (Expr.median valueName) db, ()) := by
  rfl

theorem group_by_median_bagRel
    {Input : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] {α : Type}
    [Field α] [LinearOrder α]
    (pre : Pipeline Input (Database RowSchema)) (input : Input)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName medianName : ColName)
    [FindCol RowSchema valueName α] :
    let D : Database RowSchema := runPipeline pre input
    let suffix : Pipeline (Database RowSchema)
        (Database (KeySchema ⊕ [{ name := medianName, type := α }])) :=
      Pipeline.consOp (DFOp.groupBy key)
        (Pipeline.consOp
          (DFOp.agg
            (Expr.consRow medianName (Expr.median valueName) Expr.nilRow))
          Pipeline.nil)
    List.Perm (runPipeline (pre +++ suffix) input)
      ((Database.groupBy
          (fun row => (runExpr key row).getD (Row.allNull KeySchema)) D).map
        (fun pair =>
          Row.append KeySchema [{ name := medianName, type := α }] pair.key
            (runExpr (Expr.median valueName) pair.subDB, ()))) := by
  dsimp only
  rw [runPipeline_append]
  change List.Perm
    (List.filterMap
      (fun x => some
        (Row.append KeySchema [{ name := medianName, type := α }] x.key
          (runExpr (Expr.median valueName) x.subDB, ())))
      (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema))
        (runPipeline pre input)))
    (List.map
      (fun pair =>
        Row.append KeySchema [{ name := medianName, type := α }] pair.key
          (runExpr (Expr.median valueName) pair.subDB, ()))
      (Database.groupBy
        (fun row => (runExpr key row).getD (Row.allNull KeySchema))
        (runPipeline pre input)))
  rw [filterMap_some_eq_map]

end

end LeanDBProof
