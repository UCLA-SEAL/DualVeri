import LeanDBProof.Basic
import LeanDBProof.Lemma

namespace LeanDBProof.PropertySkeleton.Raw
open LeanDBProof

/-! # Decomp: Aggregation Decomposition (Raw / loose-arg presentation)

  Given an aggregator `aggregator : Expr (Database RowSchema) (Row
  AggSchema)`, a recombine function `recombine : Database (KeySchema ⊕
  AggSchema) → Row RecombineSchema`, and a relation `rel` between
  `Row AggSchema` (global agg result) and `Row RecombineSchema`
  (recombined result), if the three satisfy the per-database
  decomposition law (`decompositionLaw`), then for any Pipeline prefix
  `pre` producing a `Database RowSchema`, applying the aggregator
  globally is related (via `rel`) to running groupBy + agg + recombine
  through the pipeline.

  `aggregator` and `key` are Exprs. `recombine` and `rel` stay as plain
  functions / relations since they are applied externally (after
  `runPipeline`), not embedded in the pipeline.

  Allowing `RecombineSchema ≠ AggSchema` matches the paper, where the
  recombined result may live in a different schema than the per-group
  aggregator output (e.g. `avg` recombines per-group averages into a
  `(min, max)` pair).

  Examples of legitimate (aggregator, recombine, rel) triples
  (aggregation decomposition):
    - count:  Eq,   recombine sums per-group counts.
    - avg:    min ≤ · ≤ max bound, recombine produces (min, max) of
              per-group averages.
    - cutoff: G ≥ min bound, recombine takes min of per-group cutoffs.
-/

theorem Decomp_aggregation_lift
    {PreInput : Type}
    {RowSchema KeySchema AggSchema RecombineSchema : Schema}
    [DecidableEq (Row KeySchema)]
    (aggregator : Expr (Database RowSchema) (Row AggSchema))
    (recombine : Database (KeySchema ⊕ AggSchema) → Row RecombineSchema)
    (rel : Option (Row AggSchema) → Row RecombineSchema → Prop)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (decompositionLaw : ∀ db : Database RowSchema,
       rel (runExpr aggregator db)
           (recombine
             ((db.groupBy
                 (fun row => (runExpr key row).getD (Row.allNull _))).filterMap
                (fun pair =>
                  (runExpr aggregator pair.subDB).map (fun aggRow =>
                    Row.append _ _ pair.key aggRow)))))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    rel
      (runExpr aggregator (runPipeline pre input))
      (recombine (runPipeline
        (pre +++ .consOp (.groupBy key)
                          (.consOp (.agg aggregator) .nil)) input)) := by
  simp only [runPipeline_append, runPipeline, runDFOp]
  exact decompositionLaw (runPipeline pre input)

end LeanDBProof.PropertySkeleton.Raw
