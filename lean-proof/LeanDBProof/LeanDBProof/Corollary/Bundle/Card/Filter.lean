import LeanDBProof.PropertySkeleton.Bundle.Card

namespace LeanDBProof.Corollary.Bundle.Card
open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

/-! # Card instance: `FilterCardinalityRel` (bundled form)

  Catalog entry: `op = filter`, `card_rel = card_le_input` (Card,
  round_004 `FilterCardinalityRel`, in scope).

  Filtering keeps a subset of the input rows, so the output row count
  is bounded above by the input row count: `|filter(D)| ≤ |D|`.

  The pipeline-level corollary is the `.replace` method:

    (filterCardLeInput e).replace pre input
      : (DataKind.flat RowSchema).size
            (runPipeline (pre +++ .consOp (DFOp.filter e) .nil) input)
          ≤ (DataKind.flat RowSchema).size (runPipeline pre input) -/

/-- Bundled Card entry for the filter / `card_le_input` catalog pair.
    The `inv` field is `List.length_filter_le`. -/
def filterCardLeInput {RowSchema : Schema}
    (e : Expr (Row RowSchema) Bool) :
    CardSpec (.flat RowSchema) (Database RowSchema) where
  op := .consOp (DFOp.filter e) .nil
  outCard := (DataKind.flat RowSchema).size
  rel := fun inputCard outputCard => outputCard ≤ inputCard
  inv := by
    intro db
    change (db.filter (fun row => (runExpr e row).getD false)).length
             ≤ db.length
    exact List.length_filter_le _ db

end LeanDBProof.Corollary.Bundle.Card
