import LeanDBProof.PropertySkeleton.Raw.Card

namespace LeanDBProof.Corollary.Raw.Card
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # Card instance: `FilterCardinalityRel` (Raw / loose-arg form)

  Catalog entry: `op = filter`, `card_rel = card_le_input` (Card,
  round_004 `FilterCardinalityRel`, in scope).

  Filtering keeps a subset of the input rows, so the output row count
  is bounded above by the input row count: `|filter(D)| ≤ |D|`. The
  algebraic content is `List.length_filter_le`; `Card_relation_lift`
  is the plumbing that lifts it into any host pipeline ending with the
  filter step.

  This file is the Raw companion to
  `Corollary/Bundle/Card/Filter.lean`; the pipeline-level corollary is
  one invocation of `Card_relation_lift` from
  `PropertySkeleton/Raw/Card.lean`. -/

/-- Op-local cardinality invariant: the filtered output's row count is
    bounded by the input row count (`List.length_filter_le`). -/
theorem Card_filter_inv {RowSchema : Schema}
    (e : Expr (Row RowSchema) Bool) :
    ∀ db : Database RowSchema,
      (DataKind.flat RowSchema).size
          (runPipeline (.consOp (DFOp.filter e) .nil) db)
        ≤ (DataKind.flat RowSchema).size db := by
  intro db
  -- Unfold `runPipeline`, `DataKind.size`, and `runDFOp` to expose
  -- `List.length` on the filtered database; then apply the standard
  -- library lemma.
  change (db.filter (fun row => (runExpr e row).getD false)).length
           ≤ db.length
  exact List.length_filter_le _ db

/-- Pipeline-level corollary: appending the filter step cannot increase
    the row count of any workload's output. -/
theorem replace_filter_cardinality
    {PreInput : Type} {RowSchema : Schema} (e : Expr (Row RowSchema) Bool)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (DataKind.flat RowSchema).size
        (runPipeline (pre +++ Pipeline.consOp
                        (DFOp.filter e) Pipeline.nil) input)
      ≤ (DataKind.flat RowSchema).size (runPipeline pre input) :=
  Card_relation_lift (.consOp (DFOp.filter e) .nil)
    ((DataKind.flat RowSchema).size)
    (fun inputCard outputCard => outputCard ≤ inputCard)
    (Card_filter_inv e) pre input

end LeanDBProof.Corollary.Raw.Card
