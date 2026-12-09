import LeanDBProof.PropertySkeleton.Bundle.Subsump

namespace LeanDBProof.Corollary.Bundle.Subsump
open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

/-! # Subsump instance: `FillnaBagEqPerRowMap` (bundled form)

  Catalog entry: `op = fillna`, `bag_rel = bag_eq_per_row_map` (Subsump,
  round_014, in scope).

  `DFOp.fillna` is a pure per-row cell transform: its output is
  `db.map f`. The `bag_eq_per_row_map` relation is exactly
  `fun d out => out.Perm (d.map f)`, so the bundle's `inv` field
  collapses to `(db.map f).Perm (db.map f)`, closed by
  `List.Perm.refl`.

  The pipeline-level corollary is the `.replace` method:

    (fillnaBagEqPerRowMap name fillValue).replace pre input
      : (runPipeline (pre +++ .consOp (DFOp.fillna name fillValue)
            .nil) input).Perm
          ((runPipeline pre input).map (fillnaRowMap name fillValue)) -/

/-- The per-row cell transform `fillna name fillValue` applies: null
    cells of `name` become `fillValue`, non-null cells are untouched. -/
def fillnaRowMap {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α) :
    Row RowSchema → Row RowSchema :=
  Row.transformAtCol finder.proof (fun cell => some (cell.getD fillValue))

/-- Bundled Subsump entry for the fillna / `bag_eq_per_row_map` catalog
    pair. The `inv` field is `List.Perm.refl`. -/
def fillnaBagEqPerRowMap {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α) :
    SubsumpSpec (.flat RowSchema) (Database RowSchema) where
  op := .consOp (DFOp.fillna name fillValue) .nil
  rel := fun d out => out.Perm (d.map (fillnaRowMap name fillValue))
  inv := by
    intro db
    change (db.map (fillnaRowMap name fillValue)).Perm
             (db.map (fillnaRowMap name fillValue))
    exact List.Perm.refl _

end LeanDBProof.Corollary.Bundle.Subsump
