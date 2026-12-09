import LeanDBProof.PropertySkeleton.Raw.Subsump

namespace LeanDBProof.Corollary.Raw.Subsump
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # Subsump instance: `FillnaBagEqPerRowMap` (Raw / loose-arg form)

  Catalog entry: `op = fillna`, `bag_rel = bag_eq_per_row_map` (Subsump,
  round_014, in scope).

  `DFOp.fillna` is a pure per-row cell transform: its output is
  `db.map f`, where `f` fills null cells of the chosen column with the
  fill value. The `bag_eq_per_row_map` relation is exactly
  `fun d out => out.Perm (d.map f)`, so the op-local obligation
  collapses to `(db.map f).Perm (db.map f)`, closed by
  `List.Perm.refl`.

  This file is the Raw companion to
  `Corollary/Bundle/Subsump/Fillna.lean`; the pipeline-level corollary
  is one invocation of `Subsump_bag` from
  `PropertySkeleton/Raw/Subsump.lean`. -/

/-- The per-row cell transform `fillna name fillValue` applies: null
    cells of `name` become `fillValue`, non-null cells are untouched.
    Matches the `runDFOp` clause for `DFOp.fillna` definitionally. -/
def fillnaRowMap {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α) :
    Row RowSchema → Row RowSchema :=
  Row.transformAtCol finder.proof (fun cell => some (cell.getD fillValue))

/-- Op-local bag invariant: the fillna output is a multiset-permutation
    of the per-row-mapped input. Definitionally both sides are
    `db.map (fillnaRowMap …)`, so `List.Perm.refl` closes it. -/
theorem Subsump_fillna_inv {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α) :
    ∀ db : Database RowSchema,
      (runPipeline (.consOp (DFOp.fillna name fillValue) .nil) db).Perm
        (db.map (fillnaRowMap name fillValue)) := by
  intro db
  -- `runPipeline (.consOp (DFOp.fillna …) .nil) db` reduces to
  -- `runDFOp (DFOp.fillna …) db = db.map (fillnaRowMap …)`.
  change (db.map (fillnaRowMap name fillValue)).Perm
           (db.map (fillnaRowMap name fillValue))
  exact List.Perm.refl _

/-- Pipeline-level corollary: appending the fillna step leaves the
    output a multiset-permutation of the per-row-mapped prefix output. -/
theorem replace_fillna_bag
    {PreInput : Type} {RowSchema : Schema} (name : ColName) {α : Type}
    [finder : FindCol RowSchema name α] (fillValue : α)
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    (runPipeline (pre +++ Pipeline.consOp
        (DFOp.fillna name fillValue) Pipeline.nil) input).Perm
      ((runPipeline pre input).map (fillnaRowMap name fillValue)) :=
  Subsump_bag (.consOp (DFOp.fillna name fillValue) .nil)
    (fun d out => out.Perm (d.map (fillnaRowMap name fillValue)))
    (Subsump_fillna_inv name fillValue) pre input

end LeanDBProof.Corollary.Raw.Subsump
