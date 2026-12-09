import LeanDBProof.Basic
import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof
namespace PropertySkeleton
namespace Bundle

noncomputable def groupByCountColAgg {RowSchema : Schema}
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α] :
    Expr (Database RowSchema) (Row [{ name := countName, type := ℕ }]) :=
  Expr.consRow countName (Expr.count valueName) Expr.nilRow

noncomputable def groupByCountColOp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α] :
    Pipeline (Database RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) :=
  Pipeline.consOp (DFOp.groupBy key)
    (Pipeline.consOp
      (DFOp.agg (groupByCountColAgg valueName countName))
      Pipeline.nil)

def groupByCountColRow {RowSchema : Schema}
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α]
    (db : Database RowSchema) :
    Row [{ name := countName, type := ℕ }] :=
  (some (db.skipNullColumn (FindCol.proof (name := valueName))).length, ())

noncomputable def groupByCountColExpected {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α]
    (db : Database RowSchema) :
    Database (KeySchema ⊕ [{ name := countName, type := ℕ }]) :=
  (Database.groupBy
      (fun row => (runExpr key row).getD (Row.allNull _)) db).map
    (fun pair =>
      Row.append _ _ pair.key
        (groupByCountColRow valueName countName pair.subDB))

noncomputable def GroupByCountColRel {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α]
    (db : Database RowSchema)
    (out : Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) :
    Prop :=
  out.Perm (groupByCountColExpected key valueName countName db)

noncomputable def groupByCountColSpec {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α] :
    SubsumpSpec (DataKind.flat RowSchema)
      (Database (KeySchema ⊕ [{ name := countName, type := ℕ }])) where
  op := groupByCountColOp key valueName countName
  rel := GroupByCountColRel key valueName countName
  inv := by
    intro db
    simp [GroupByCountColRel, groupByCountColExpected,
      groupByCountColOp, groupByCountColAgg, groupByCountColRow,
      runPipeline, runDFOp, runExpr, Database.skipNullColumn]

theorem group_by_count_col_bag {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (valueName countName : ColName) {α : Type}
    [FindCol RowSchema valueName α]
    {PreInput : Type} (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput) :
    GroupByCountColRel key valueName countName (runPipeline pre input)
      (runPipeline
        (pre +++ (groupByCountColSpec key valueName countName).op) input) :=
  (groupByCountColSpec key valueName countName).replace pre input

end Bundle
end PropertySkeleton
end LeanDBProof
