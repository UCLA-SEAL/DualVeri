import LeanDBProof.PropertySkeleton.Raw.Decomp

namespace LeanDBProof.PropertySkeleton.Bundle
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # Decomp: Aggregation Decomposition (bundled form)

  `DecompTriple RowSchema AggSchema RecombSchema` records an
  aggregator–recombiner–relation triple together with the proof that
  the three jointly satisfy the Schema-level decomposition law (the
  `decomp` field). Because the proof is a structure field, every
  inhabitant of `DecompTriple` is by construction a valid
  decomposition triple — the (agg, recombine, rel) trio cannot be
  bundled without also providing the consistency witness.

  The loose-argument theorem `Decomp_aggregation_lift` from
  `Raw.Decomp` remains available for cases where the three pieces are
  produced or consumed separately; `DecompTriple.replace` below is
  the pipeline-level lift specialised for the bundled form. -/

structure DecompTriple
    (RowSchema AggSchema RecombSchema : Schema) where
  agg       : Expr (Database RowSchema) (Row AggSchema)
  recombine : ∀ {KeySchema : Schema},
              Database (KeySchema ⊕ AggSchema) → Row RecombSchema
  rel       : Option (Row AggSchema) → Row RecombSchema → Prop
  decomp    : ∀ {KeySchema : Schema} [DecidableEq (Row KeySchema)]
                (key : Row RowSchema → Row KeySchema)
                (db : Database RowSchema),
              rel (runExpr agg db)
                  (recombine
                    ((db.groupBy key).filterMap (fun pair =>
                      (runExpr agg pair.subDB).map (fun aggRow =>
                        Row.append _ _ pair.key aggRow))))

/-- Pipeline-level decomposition equation for a `DecompTriple`. The
    bundle's Schema-level `decomp` field is lifted through
    `Decomp_aggregation_lift` once, so every aggregator
    presented as a `DecompTriple` inherits the pipeline-level law
    uniformly. -/
theorem DecompTriple.replace
    {PreInput : Type}
    {RowSchema AggSchema RecombSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (t : DecompTriple RowSchema AggSchema RecombSchema)
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    t.rel
      (runExpr t.agg (runPipeline pre input))
      (t.recombine (runPipeline
        (pre +++ .consOp (.groupBy key)
                          (.consOp (.agg t.agg) .nil)) input)) :=
  Decomp_aggregation_lift t.agg t.recombine t.rel key
    (t.decomp (fun row => (runExpr key row).getD (Row.allNull _)))
    pre input

end LeanDBProof.PropertySkeleton.Bundle
