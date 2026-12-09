import LeanDBProof.Basic

namespace LeanDBProof

abbrev CountDistinctSchema (countName : ColName) : Schema :=
  [{ name := countName, type := Nat }]

abbrev aggCountDistinctOp {RowSchema : Schema} (valueName countName : ColName)
    {α : Type} [DecidableEq α] [FindCol RowSchema valueName α] :
    DFOp (.flat RowSchema) (.flat (CountDistinctSchema countName)) :=
  DFOp.aggAll
    (Expr.consRow countName (Expr.countDistinct valueName) Expr.nilRow)

abbrev countDistinctValue {RowSchema : Schema} (valueName : ColName)
    {α : Type} [DecidableEq α] [FindCol RowSchema valueName α]
    (db : Database RowSchema) : Nat :=
  (Database.skipNullColumn db (FindCol.proof (RowSchema := RowSchema)
    (name := valueName) (ColType := α))).eraseDups.length

def CountDistinctBagRel {RowSchema : Schema} (valueName countName : ColName)
    {α : Type} [DecidableEq α] [FindCol RowSchema valueName α]
    (db : Database RowSchema)
    (out : Database (CountDistinctSchema countName)) : Prop :=
  List.Perm out [((some (countDistinctValue valueName db : Nat), ()))]

theorem agg_count_distinct_bag_rel {Input : Type} {RowSchema : Schema}
    (prefixPipe : Pipeline Input (Database RowSchema)) (input : Input)
    (valueName countName : ColName)
    {α : Type} [DecidableEq α] [FindCol RowSchema valueName α] :
    let db := runPipeline prefixPipe input
    CountDistinctBagRel valueName countName db
      (runDFOp (aggCountDistinctOp valueName countName) db) := by
  intro db
  unfold CountDistinctBagRel aggCountDistinctOp countDistinctValue
  simp [runDFOp, runExpr, Database.skipNullColumn]

end LeanDBProof
