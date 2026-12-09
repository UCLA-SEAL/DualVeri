import LeanDBProof.PropertySkeleton.Raw.Decomp

namespace LeanDBProof.PropertySkeleton.Typeclass
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # Decomp: Aggregation Decomposition (typeclass form)

  `AggDecomposable agg recombine rel` is the classification form of
  `Bundle.DecompTriple`: the three components that were structure
  *fields* are lifted into class *parameters* (the instance-search
  key), and the only member left is the Schema-level decomposition
  proof. Because the class is `Prop`-valued, any two instances with
  the same key are interchangeable, so the "one value per key"
  requirement of instance search holds by construction.

  Registering `instance : AggDecomposable (maxAgg ..) (maxRecombine ..)
  (maxRel ..)` puts the decomposition law for that exact triple into
  the instance table. A use site applies `AggDecomposable.replace`
  with the three components spelled as named arguments; instance
  search then supplies the proof — the proof witness itself is never
  passed by name.

  Limitation found in practice: the components cannot be inferred
  from a stated pipeline-level goal alone. `recombine` is a
  `∀ {KeySchema}, ..` function, so the goal contains `?recombine`
  applied to a concrete key schema — not a unification pattern — and
  elaboration reports the instance problem as stuck. Use sites must
  therefore name the components (see `Corollary/Typeclass/Decomp`).

  Trade-off vs `Bundle.DecompTriple`: the bundled form carries all
  four pieces under one short name (`maxDecomp "age"`), while this
  form spells the three data components per use site and has only the
  proof delivered by search. -/

class AggDecomposable
    {RowSchema AggSchema RecombSchema : Schema}
    (agg : Expr (Database RowSchema) (Row AggSchema))
    (recombine : ∀ {KeySchema : Schema},
      Database (KeySchema ⊕ AggSchema) → Row RecombSchema)
    (rel : Option (Row AggSchema) → Row RecombSchema → Prop) : Prop where
  decomp : ∀ {KeySchema : Schema} [DecidableEq (Row KeySchema)]
             (key : Row RowSchema → Row KeySchema)
             (db : Database RowSchema),
           rel (runExpr agg db)
               (recombine
                 ((db.groupBy key).filterMap (fun pair =>
                   (runExpr agg pair.subDB).map (fun aggRow =>
                     Row.append _ _ pair.key aggRow))))

/-- Pipeline-level decomposition law, delivered by instance search.
    The components `agg` / `recombine` / `rel` are implicit: at a use
    site they are read off the stated goal by unification, after which
    `[law : AggDecomposable ..]` is synthesized from the instance
    table. Mirrors `DecompTriple.replace` otherwise. -/
theorem AggDecomposable.replace
    {PreInput : Type}
    {RowSchema AggSchema RecombSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    {agg : Expr (Database RowSchema) (Row AggSchema)}
    {recombine : ∀ {KeySchema : Schema},
      Database (KeySchema ⊕ AggSchema) → Row RecombSchema}
    {rel : Option (Row AggSchema) → Row RecombSchema → Prop}
    [law : AggDecomposable agg recombine rel]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    rel
      (runExpr agg (runPipeline pre input))
      (recombine (runPipeline
        (pre +++ .consOp (.groupBy key)
                          (.consOp (.agg agg) .nil)) input)) :=
  Decomp_aggregation_lift agg recombine rel key
    (law.decomp (fun row => (runExpr key row).getD (Row.allNull _)))
    pre input

end LeanDBProof.PropertySkeleton.Typeclass
