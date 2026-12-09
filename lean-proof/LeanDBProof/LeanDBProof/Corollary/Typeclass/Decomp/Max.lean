import LeanDBProof.PropertySkeleton.Typeclass.Decomp
import LeanDBProof.Corollary.Bundle.Decomp.Max

namespace LeanDBProof.Corollary.Typeclass.Decomp
open LeanDBProof
open LeanDBProof.PropertySkeleton.Typeclass
open LeanDBProof.Corollary.Bundle.Decomp

/-! # Typeclass instance: max decomposition

  Registers `(maxAgg, maxRecombine, maxRel)` as an `AggDecomposable`
  triple. The Schema-level proof is `max_decomp` from the Bundle
  corollary — the same proof `maxDecomp` packs into its `decomp`
  field; only the delivery mechanism differs.

  All parameters are implicit / instance-implicit because instance
  search determines them by unifying the registered head
  `AggDecomposable (maxAgg colName outName) ..` against the key built
  from a use site's goal. -/

instance maxAggDecomposable
    {RowSchema : Schema} {colName : ColName} {α : Type}
    [LinearOrder α] [FindCol RowSchema colName α]
    {outName : ColName} :
    AggDecomposable (maxAgg (RowSchema := RowSchema) colName outName)
                    (maxRecombine (α := α) outName)
                    (maxRel (α := α) outName) where
  decomp := fun key db => max_decomp colName key db outName

/-! ## Usage

  The three components are supplied as named arguments — goal-driven
  inference gets stuck on the higher-order `recombine` parameter (see
  the note in `PropertySkeleton/Typeclass/Decomp.lean`). What instance
  search contributes is the proof: no `decomp` witness and no bundle
  value is passed; `[law]` is synthesized from `maxAggDecomposable`.

  Compare `Examples/Bundle.lean`, where the same fact is produced as
  `(maxDecomp "age").replace ..` — one name carrying components and
  proof together. -/

abbrev DeptAgeSchema : Schema := [⟨"dept", String⟩, ⟨"age", Int⟩]

example
    (pre : Pipeline Unit (Database DeptAgeSchema))
    (input : Unit) :
    maxRel "max"
      (runExpr (maxAgg (RowSchema := DeptAgeSchema) (α := Int) "age")
        (runPipeline pre input))
      (maxRecombine "max" (runPipeline
        (pre +++ .consOp
          (.groupBy
            (Expr.consRow "dept" (Expr.byName "dept") Expr.nilRow))
          (.consOp (.agg (maxAgg "age")) .nil)) input)) :=
  AggDecomposable.replace
    (agg := maxAgg (RowSchema := DeptAgeSchema) (α := Int) "age")
    (recombine := maxRecombine (α := Int) "max")
    (rel := maxRel (α := Int) "max")
    (Expr.consRow "dept" (Expr.byName "dept") Expr.nilRow)
    pre input

/-! ## DecidableEq-style usage

  `decomposable_with_either_key` is a generic theorem written the way
  `[DecidableEq α]`-style lemmas are: the decomposition law is an
  anonymous instance hypothesis `[AggDecomposable agg recombine rel]`,
  and the proof consumes it twice through `AggDecomposable.replace`
  without ever naming a witness — the same way a proof uses `x == y`
  without naming the `DecidableEq` instance.

  The `example` below instantiates the generic theorem at the max
  triple. Its `[AggDecomposable ..]` hypothesis is discharged
  automatically by the registered `maxAggDecomposable` — the same way
  a `[DecidableEq α]` lemma applies to `Int` because `DecidableEq Int`
  is registered. -/

theorem decomposable_with_either_key
    {PreInput : Type}
    {RowSchema AggSchema RecombSchema : Schema}
    {FirstKeySchema SecondKeySchema : Schema}
    [DecidableEq (Row FirstKeySchema)]
    [DecidableEq (Row SecondKeySchema)]
    {agg : Expr (Database RowSchema) (Row AggSchema)}
    {recombine : ∀ {KeySchema : Schema},
      Database (KeySchema ⊕ AggSchema) → Row RecombSchema}
    {rel : Option (Row AggSchema) → Row RecombSchema → Prop}
    [AggDecomposable agg recombine rel]
    (firstKey : Expr (Row RowSchema) (Row FirstKeySchema))
    (secondKey : Expr (Row RowSchema) (Row SecondKeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    rel (runExpr agg (runPipeline pre input))
        (recombine (runPipeline
          (pre +++ .consOp (.groupBy firstKey)
                            (.consOp (.agg agg) .nil)) input))
    ∧ rel (runExpr agg (runPipeline pre input))
        (recombine (runPipeline
          (pre +++ .consOp (.groupBy secondKey)
                            (.consOp (.agg agg) .nil)) input)) := by
  exact ⟨AggDecomposable.replace firstKey pre input,
         AggDecomposable.replace secondKey pre input⟩

example
    (pre : Pipeline Unit (Database DeptAgeSchema))
    (input : Unit) :
    maxRel "max"
      (runExpr (maxAgg (RowSchema := DeptAgeSchema) (α := Int) "age")
        (runPipeline pre input))
      (maxRecombine "max" (runPipeline
        (pre +++ .consOp
          (.groupBy
            (Expr.consRow "dept" (Expr.byName "dept") Expr.nilRow))
          (.consOp (.agg (maxAgg "age")) .nil)) input))
    ∧ maxRel "max"
      (runExpr (maxAgg (RowSchema := DeptAgeSchema) (α := Int) "age")
        (runPipeline pre input))
      (maxRecombine "max" (runPipeline
        (pre +++ .consOp
          (.groupBy
            (Expr.consRow "age" (Expr.byName "age") Expr.nilRow))
          (.consOp (.agg (maxAgg "age")) .nil)) input)) :=
  decomposable_with_either_key
    (recombine := maxRecombine (α := Int) "max")
    (Expr.consRow "dept" (Expr.byName "dept") Expr.nilRow)
    (Expr.consRow "age" (Expr.byName "age") Expr.nilRow)
    pre input

end LeanDBProof.Corollary.Typeclass.Decomp
