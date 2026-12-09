import LeanDBProof.Basic
import LeanDBProof.Lemma.Pipeline

namespace LeanDBProof

/-- The aggregate expression used by Spark's `agg_product` operator. -/
def aggProductExpr {S : Schema} {inName outName : ColName} {α : Type}
    [CommMonoid α] [inst : FindCol S inName α] :
    Expr (Database S) (Row [{ name := outName, type := α }]) :=
  Expr.consRow outName (@Expr.product S inName α inferInstance inst)
    Expr.nilRow

/-- The `agg_product` DataFrame operator: aggregate all rows into one row. -/
def aggProductOp {S : Schema} {inName outName : ColName} {α : Type}
    [CommMonoid α] [FindCol S inName α] :
    DFOp (.flat S) (.flat [{ name := outName, type := α }]) :=
  DFOp.aggAll (aggProductExpr (S := S) (inName := inName)
    (outName := outName) (α := α))

/-- The one output row that carries the product over all non-null inputs. -/
def aggProductRow {S : Schema} {inName outName : ColName} {α : Type}
    [CommMonoid α] [inst : FindCol S inName α] (db : Database S) :
    Row [{ name := outName, type := α }] :=
  (((Database.skipNullColumn db inst.proof).prod : α), ())

/-- Bag relation for `agg_product`: exactly the singleton aggregate row. -/
def AggProductBagRel {S : Schema} {inName outName : ColName} {α : Type}
    [CommMonoid α] [FindCol S inName α] (db : Database S)
    (out : Database [{ name := outName, type := α }]) : Prop :=
  List.Perm out [aggProductRow (S := S) (inName := inName)
    (outName := outName) (α := α) db]

/-- Running any prefix and then `agg_product` produces exactly one aggregate row. -/
theorem agg_product_prefix_bagRel
    {In : Type} {S : Schema} {inName outName : ColName} {α : Type}
    [CommMonoid α] [FindCol S inName α]
    (pref : Pipeline In (Database S)) (input : In) :
    let D : Database S := runPipeline pref input
    AggProductBagRel (S := S) (inName := inName) (outName := outName)
      (α := α) D
      (runPipeline
        (pref +++ Pipeline.consOp
          (aggProductOp (S := S) (inName := inName) (outName := outName)
            (α := α))
          Pipeline.nil)
        input) := by
  dsimp [AggProductBagRel, aggProductOp, aggProductExpr, aggProductRow]
  rw [runPipeline_append]
  exact List.Perm.refl _

end LeanDBProof
