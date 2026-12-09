import LeanDBProof.Lemma
import LeanDBProof.PropertySkeleton.Bundle.Decomp

namespace LeanDBProof.Corollary.Bundle.Decomp
open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

/-! # Decomp instance: max decomposition (R-eq, Choice X / PySpark-faithful)

  Global max of a column equals the recombined max of per-group maxes.
  Generic over `[LinearOrder α]` and over the *output column name*
  `outName` (the alias under which the max value is exposed in the
  result schema). PySpark-faithful: outer Option always `some`;
  cell-level `none` represents "all values null". Recombine drops
  `none` cells via `filterMap id`.

  The trailing `outName` parameter on each loose def has the default
  `"max"`, so existing call sites that do not care about renaming
  the result column (e.g. `maxAgg colName`) continue to work. Call
  sites that want a custom alias write `maxAgg colName (outName :=
  "max_age")` (or positional). -/

abbrev MaxSchema (α : Type) (outName : ColName := "max") : Schema :=
  [⟨outName, α⟩]

/-- Max aggregator (Choice X). The result row carries a single cell
    named `outName` (default `"max"`). -/
def maxAgg {RowSchema : Schema} (colName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema colName α]
    (outName : ColName := "max") :
    Expr (Database RowSchema) (Row (MaxSchema α outName)) :=
  Expr.consRow outName (Expr.max colName) Expr.nilRow

/-- Recombine: extract per-group `outName` cells, drop `none`s, emit
    `none` (all empty) or `some (foldl-max ...)` accordingly. -/
noncomputable def maxRecombine {KeySchema : Schema} {α : Type}
    [LinearOrder α] (outName : ColName := "max") :
    Database (KeySchema ⊕ MaxSchema α outName)
    → Row (MaxSchema α outName) :=
  fun perGroupResults =>
    let maxExpr : Expr (Row (KeySchema ⊕ MaxSchema α outName)) α :=
      Expr.byName outName
    let maxes : List α :=
      (perGroupResults.map (fun row => runExpr maxExpr row)).filterMap id
    ((match maxes with
      | []      => (none : Option α)
      | x :: xs => some (xs.foldl (· ⊔ ·) x)),
     ())

/-- R-eq relation: cell-level equality on the `outName` cell. -/
def maxRel {α : Type} (outName : ColName := "max") :
    Option (Row (MaxSchema α outName)) → Row (MaxSchema α outName) → Prop :=
  fun aggResult recombResult =>
    match aggResult with
    | none   => False
    | some a =>
        runExpr (Expr.byName outName
            : Expr (Row (MaxSchema α outName)) α) a
          = runExpr (Expr.byName outName
              : Expr (Row (MaxSchema α outName)) α) recombResult

theorem max_decomp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (colName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema colName α]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema)
    (outName : ColName := "max") :
    maxRel outName (runExpr (maxAgg colName outName) db)
      (maxRecombine outName
        ((db.groupBy key).filterMap
          (fun pair => (runExpr (maxAgg colName outName) pair.subDB).map
            (fun aggRow => Row.append _ _ pair.key aggRow)))) := by
  unfold maxRel maxAgg maxRecombine
  simp only [runExpr, Database.skipNullColumn, Expr.byName, FindCol.proof,
             Row.getCol, Option.map_some]
  rw [show ∀ (g : KeyDBPair KeySchema RowSchema
                  → Row (KeySchema ⊕ MaxSchema α outName)),
        (Database.groupBy key db).filterMap (fun pair => some (g pair))
          = (Database.groupBy key db).map g from
      fun _ => _root_.List.filterMap_eq_map_iff_forall_eq_some.mpr
        (fun _ _ => rfl)]
  simp only [_root_.List.map_map, Function.comp_def,
             Row.getCol_appendRight, Row.getCol]
  -- Inlined max decomposition. Previously closed via
  -- `groupBy_listMax_filterMap_f`, a thin wrapper over the op-generic
  -- core `groupBy_fold1_op_eq (· ⊔ ·)`. We prove the `⊔`-fold
  -- decomposition here directly, leaning only on the generic structural
  -- lemmas `groupBy_perm` / `groupBy_flatMap_filterMap_eq` plus the
  -- pure-`List` fold1 helpers from `Lemma/ListUtil`.
  set colProj :=
    Row.getCol (FindCol.proof : ColumnRef RowSchema colName α)
  have key_decomp :
      List.fold1 (· ⊔ ·) ((db.map colProj).filterMap id)
        = List.fold1 (· ⊔ ·)
            (((Database.groupBy key db).map (fun pair =>
              List.fold1 (· ⊔ ·)
                ((pair.subDB.map colProj).filterMap id))).filterMap id) := by
    have h_perm_filterMap :
        ((((Database.groupBy key db).flatMap (·.subDB)).map
            colProj).filterMap id).Perm
          ((db.map colProj).filterMap id) :=
      ((Database.groupBy_perm key db).map colProj).filterMap id
    rw [← List.fold1_perm_eq (· ⊔ · : α → α → α) h_perm_filterMap,
        Database.groupBy_flatMap_filterMap_eq key colProj db]
    rw [List.fold1_flatten_eq_fold1_filterMap (· ⊔ · : α → α → α)
        ((Database.groupBy key db).map (fun pair =>
          (pair.subDB.map colProj).filterMap id))]
    rw [_root_.List.map_map, Function.comp_def]
  exact key_decomp

/-! ## Bundled instance

  `maxDecomp` packages `maxAgg`, `maxRecombine`, `maxRel`, and
  `max_decomp` into a `DecompTriple`. The pipeline-level fact is
  obtained by `(maxDecomp colName).replace key pre input`.

  `outName` (default `"max"`) chooses the alias under which the max
  value appears in the result schema. -/

noncomputable def maxDecomp {RowSchema : Schema}
    (colName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema colName α] (outName : ColName := "max") :
    DecompTriple RowSchema
      (MaxSchema α outName) (MaxSchema α outName) where
  agg       := maxAgg colName outName
  recombine := maxRecombine outName
  rel       := maxRel outName
  decomp    := fun key db => max_decomp colName key db outName

end LeanDBProof.Corollary.Bundle.Decomp
