import LeanDBProof.Lemma
import LeanDBProof.PropertySkeleton.Raw.Decomp

namespace LeanDBProof.Corollary.Raw.Decomp
open LeanDBProof
open LeanDBProof.PropertySkeleton.Raw

/-! # Decomp instance: max decomposition (Raw / loose-arg form)

  Global max of a column equals the recombined max of per-group maxes.
  Generic over `[LinearOrder α]`. PySpark-faithful: outer Option always
  `some`; cell-level `none` represents "all values null". Recombine
  drops `none` cells via `filterMap id`.

  This file is the Raw companion to `Corollary/Bundle/Decomp/Max.lean`;
  it keeps the original `(maxAgg, maxRecombine, maxRel, max_decomp,
  replace_max_with_groupby_max)` presentation so users wanting the
  loose-argument theorem layer can read it side-by-side with the
  bundled form. -/

abbrev MaxSchema (α : Type) : Schema := [⟨"max", α⟩]

/-- Max aggregator (Choice X). -/
def maxAgg {RowSchema : Schema} (colName : ColName) {α : Type}
    [LinearOrder α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (MaxSchema α)) :=
  Expr.consRow "max" (Expr.max colName) Expr.nilRow

/-- Recombine: extract per-group `max` cells, drop `none`s, emit
    `none` (all empty) or `some (foldl-max ...)` accordingly. -/
noncomputable def maxRecombine {KeySchema : Schema} {α : Type}
    [LinearOrder α] :
    Database (KeySchema ⊕ MaxSchema α) → Row (MaxSchema α) :=
  fun perGroupResults =>
    let maxExpr : Expr (Row (KeySchema ⊕ MaxSchema α)) α :=
      Expr.byName "max"
    let maxes : List α :=
      (perGroupResults.map (fun row => runExpr maxExpr row)).filterMap id
    ((match maxes with
      | []      => (none : Option α)
      | x :: xs => some (xs.foldl (· ⊔ ·) x)),
     ())

/-- R-eq relation: cell-level equality. -/
def maxRel {α : Type} :
    Option (Row (MaxSchema α)) → Row (MaxSchema α) → Prop :=
  fun aggResult recombResult =>
    match aggResult with
    | none   => False
    | some a =>
        runExpr (Expr.byName "max" : Expr (Row (MaxSchema α)) α) a
          = runExpr (Expr.byName "max" : Expr (Row (MaxSchema α)) α)
              recombResult

theorem max_decomp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (colName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema colName α]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    maxRel (runExpr (maxAgg colName) db)
      (maxRecombine
        ((db.groupBy key).filterMap
          (fun pair => (runExpr (maxAgg colName) pair.subDB).map
            (fun aggRow => Row.append _ _ pair.key aggRow)))) := by
  unfold maxRel maxAgg maxRecombine
  simp only [runExpr, Database.skipNullColumn, Expr.byName, FindCol.proof,
             Row.getCol, Option.map_some]
  rw [show ∀ (g : KeyDBPair KeySchema RowSchema → Row (KeySchema ⊕ MaxSchema α)),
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

theorem replace_max_with_groupby_max
    {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (colName : ColName) {α : Type} [LinearOrder α]
    [FindCol RowSchema colName α]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    maxRel
      (runExpr (maxAgg colName) (runPipeline pre input))
      (maxRecombine (runPipeline
        (pre +++ .consOp (.groupBy key)
          (.consOp (.agg (maxAgg colName)) .nil)) input)) :=
  Decomp_aggregation_lift (maxAgg colName) maxRecombine maxRel key
    (max_decomp colName (fun row => (runExpr key row).getD (Row.allNull _)))
    pre input

end LeanDBProof.Corollary.Raw.Decomp
