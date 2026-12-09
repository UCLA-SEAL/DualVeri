import LeanDBProof.PropertySkeleton.Bundle.Subsump

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace LeanDBProof
namespace PropertySkeleton
namespace Bundle

/-- The one-column output schema for `count_distinct`. -/
def aggCountDistinctSchema (outName : ColName) : Schema :=
  [{ name := outName, type := ℕ }]

/-- The aggregate expression computing one row with a count-distinct cell. -/
def aggCountDistinctExpr (S : Schema) (inName outName : ColName)
    (α : Type) [DecidableEq α] [FindCol S inName α] :
    Expr (Database S) (Row (aggCountDistinctSchema outName)) :=
  Expr.consRow outName (Expr.countDistinct (RowSchema := S) inName)
    Expr.nilRow

/-- The workload suffix for global `count_distinct`: a single `aggAll` op. -/
def aggCountDistinctOp (S : Schema) (inName outName : ColName)
    (α : Type) [DecidableEq α] [FindCol S inName α] :
    Pipeline (Database S) (Database (aggCountDistinctSchema outName)) :=
  Pipeline.consOp
    (DFOp.aggAll (aggCountDistinctExpr S inName outName α))
    Pipeline.nil

/-- The exact singleton bag expected from global `count_distinct`. -/
def aggCountDistinctExpected (inName : ColName) {S : Schema}
    (outName : ColName) (α : Type) [DecidableEq α]
    [FindCol S inName α] (db : Database S) :
    Row (aggCountDistinctSchema outName) :=
  (some ((Database.skipNullColumn db
    (FindCol.proof : ColumnRef S inName α)).eraseDups.length), ())

/-- Bag relation: exactly one row, whose cell is the distinct non-null count. -/
def aggCountDistinctRel (S : Schema) (inName outName : ColName)
    (α : Type) [DecidableEq α] [FindCol S inName α] :
    Database S → Database (aggCountDistinctSchema outName) → Prop :=
  fun db out =>
    List.Perm out [aggCountDistinctExpected inName outName α db]

/-- Bundled subsumption spec for global `count_distinct`. -/
def aggCountDistinctSpec (S : Schema) (inName outName : ColName)
    (α : Type) [DecidableEq α] [FindCol S inName α] :
    SubsumpSpec (DataKind.flat S) (Database (aggCountDistinctSchema outName)) where
  op := aggCountDistinctOp S inName outName α
  rel := aggCountDistinctRel S inName outName α
  inv := by
    intro db
    unfold aggCountDistinctRel aggCountDistinctOp aggCountDistinctExpected
      aggCountDistinctExpr aggCountDistinctSchema
    rfl

/-- Appending global `count_distinct` produces exactly the singleton aggregate bag. -/
theorem aggCountDistinct_pipeline_bag
    {PreInput : Type} {S : Schema} (inName outName : ColName)
    (α : Type) [DecidableEq α] [FindCol S inName α]
    (pre : Pipeline PreInput (Database S)) (input : PreInput) :
    aggCountDistinctRel S inName outName α (runPipeline pre input)
      (runPipeline
        (pre +++ aggCountDistinctOp S inName outName α) input) := by
  exact (aggCountDistinctSpec S inName outName α).replace pre input

end Bundle
end PropertySkeleton
end LeanDBProof
