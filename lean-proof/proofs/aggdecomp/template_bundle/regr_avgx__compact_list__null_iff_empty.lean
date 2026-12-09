import LeanDBProof.PropertySkeleton.Bundle.Decomp
import LeanDBProof.Lemma.GroupBy
import LeanDBProof.Lemma.Pipeline

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace RegrAvgxCompactList

abbrev avgCol : ColName := "regr_avgx"
abbrev valuesCol : ColName := "values"
abbrev countCol : ColName := "count"
abbrev anyCol : ColName := "any"

abbrev AggSchema (α : Type) : Schema :=
  [{ name := avgCol, type := α }]

abbrev RecombineSchema (α : Type) : Schema :=
  [ { name := valuesCol, type := List α },
    { name := countCol, type := Nat },
    { name := anyCol, type := Bool } ]

noncomputable def aggregator {RowSchema : Schema} (colName : ColName)
    {α : Type} [Field α] [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row (AggSchema α)) :=
  Expr.consRow avgCol (Expr.avg colName) Expr.nilRow

def compactValues {KeySchema : Schema} {α : Type} :
    Database (KeySchema ⊕ AggSchema α) → List α :=
  List.filterMap fun row =>
    Row.getCol (ColumnRef.appendRight KeySchema (ColumnRef.head :
      ColumnRef (AggSchema α) avgCol α)) row

def compact_list {KeySchema : Schema} {α : Type} :
    Database (KeySchema ⊕ AggSchema α) → Row (RecombineSchema α) :=
  fun db =>
    let vals := compactValues (KeySchema := KeySchema) (α := α) db
    (some vals, some vals.length, some (!vals.isEmpty), ())

def globalCell {α : Type} : Option (Row (AggSchema α)) → Option α
  | some (v, ()) => v
  | none => none

def null_iff_empty {α : Type} :
    Option (Row (AggSchema α)) → Row (RecombineSchema α) → Prop :=
  fun g r =>
    match r with
    | (some vals, some n, some any, ()) =>
        n = vals.length ∧ any = (!vals.isEmpty) ∧
          (globalCell g = none ↔ vals = [])
    | _ => False

lemma avg_none_iff {RowSchema : Schema} {colName : ColName} {α : Type}
    [Field α] [FindCol RowSchema colName α] (db : Database RowSchema) :
    runExpr (Expr.avg colName : Expr (Database RowSchema) α) db = none ↔
      db.skipNullColumn (FindCol.proof (RowSchema := RowSchema)
        (name := colName) (ColType := α)) = [] := by
  simp [runExpr]

lemma avg_some_iff {RowSchema : Schema} {colName : ColName} {α : Type}
    [Field α] [FindCol RowSchema colName α] (db : Database RowSchema) :
    (∃ v, runExpr (Expr.avg colName : Expr (Database RowSchema) α) db =
      some v) ↔
      db.skipNullColumn (FindCol.proof (RowSchema := RowSchema)
        (name := colName) (ColType := α)) ≠ [] := by
  constructor
  · rintro ⟨v, hv⟩ hnil
    have hn := (avg_none_iff (RowSchema := RowSchema) (colName := colName)
      (α := α) db).mpr hnil
    simp [hv] at hn
  · intro hne
    cases h : runExpr (Expr.avg colName : Expr (Database RowSchema) α) db with
    | none =>
      have hnil := (avg_none_iff (RowSchema := RowSchema)
        (colName := colName) (α := α) db).mp h
      exact False.elim (hne hnil)
    | some v => exact ⟨v, rfl⟩

lemma compactValues_eq {RowSchema KeySchema : Schema} {colName : ColName}
    {α : Type} [Field α] [FindCol RowSchema colName α]
    [DecidableEq (Row KeySchema)] (key : Row RowSchema → Row KeySchema)
    (db : Database RowSchema) :
    compactValues (KeySchema := KeySchema) (α := α)
      (List.filterMap
        (fun pair =>
          Option.map
            (fun aggRow => Row.append KeySchema (AggSchema α) pair.key aggRow)
            (runExpr (aggregator (RowSchema := RowSchema) colName (α := α))
              pair.subDB))
        (Database.groupBy key db)) =
      ((Database.groupBy key db).map
        (fun pair => runExpr (Expr.avg colName : Expr (Database RowSchema) α)
          pair.subDB)).filterMap id := by
  simp only [compactValues, aggregator, List.filterMap_filterMap]
  rw [List.filterMap_map]
  apply List.filterMap_congr
  intro pair _
  simp [runExpr, Row.getCol_appendRight, Row.getCol]

lemma flatten_skips_eq_nil_of_filterMap_avg_eq_nil
    {RowSchema KeySchema : Schema} {colName : ColName} {α : Type}
    [Field α] [FindCol RowSchema colName α]
    (groups : List (KeyDBPair KeySchema RowSchema))
    (h : List.filterMap
        (fun pair => runExpr (Expr.avg colName : Expr (Database RowSchema) α)
          pair.subDB) groups = []) :
    (groups.map (fun pair => pair.subDB.skipNullColumn
      (FindCol.proof (RowSchema := RowSchema) (name := colName)
        (ColType := α)))).flatten = [] := by
  induction groups with
  | nil => simp
  | cons pair rest ih =>
    rw [List.filterMap_cons] at h
    cases havg : runExpr (Expr.avg colName : Expr (Database RowSchema) α)
        pair.subDB with
    | none =>
      have hrest : List.filterMap
          (fun pair => runExpr (Expr.avg colName : Expr (Database RowSchema) α)
            pair.subDB) rest = [] := by
        simpa only [havg] using h
      have hp : pair.subDB.skipNullColumn
          (FindCol.proof (RowSchema := RowSchema) (name := colName)
            (ColType := α)) = [] :=
        (avg_none_iff (RowSchema := RowSchema) (colName := colName)
          (α := α) pair.subDB).mp havg
      simp [hp, ih hrest]
    | some v =>
      simp [havg] at h

lemma filterMap_avg_empty_iff {RowSchema KeySchema : Schema} {colName : ColName}
    {α : Type} [Field α] [FindCol RowSchema colName α]
    [DecidableEq (Row KeySchema)] (key : Row RowSchema → Row KeySchema)
    (db : Database RowSchema) :
    (((Database.groupBy key db).map
        (fun pair => runExpr (Expr.avg colName : Expr (Database RowSchema) α)
          pair.subDB)).filterMap id = []) ↔
      db.skipNullColumn (FindCol.proof (RowSchema := RowSchema)
        (name := colName) (ColType := α)) = [] := by
  rw [List.filterMap_map]
  constructor
  · intro h
    have hflat := flatten_skips_eq_nil_of_filterMap_avg_eq_nil
      (RowSchema := RowSchema) (KeySchema := KeySchema) (colName := colName)
      (α := α) (Database.groupBy key db) h
    have hp := Database.skipNullColumn_groupBy_perm
      (FindCol.proof (RowSchema := RowSchema) (name := colName)
        (ColType := α)) key db
    have hp' : (db.skipNullColumn (FindCol.proof (RowSchema := RowSchema)
        (name := colName) (ColType := α))).Perm [] := by
      simpa [hflat] using hp.symm
    exact List.Perm.eq_nil hp'
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    simp only [List.mem_filterMap] at hx
    rcases hx with ⟨pair, hpair, hxo⟩
    have hrun : runExpr (Expr.avg colName : Expr (Database RowSchema) α)
        pair.subDB = some x := by
      simpa [Function.comp_def] using hxo
    have hne : pair.subDB.skipNullColumn
        (FindCol.proof (RowSchema := RowSchema) (name := colName)
          (ColType := α)) ≠ [] := by
      exact (avg_some_iff (RowSchema := RowSchema) (colName := colName)
        (α := α) pair.subDB).mp ⟨x, hrun⟩
    have hp := Database.exists_perm_skipNull_pair_append
      (FindCol.proof (RowSchema := RowSchema) (name := colName)
        (ColType := α)) key db hpair
    rcases hp with ⟨rest, hperm⟩
    have hdbne : db.skipNullColumn
        (FindCol.proof (RowSchema := RowSchema) (name := colName)
          (ColType := α)) ≠ [] := by
      intro hdb
      have hp' : ([] : List α).Perm (pair.subDB.skipNullColumn
          (FindCol.proof (RowSchema := RowSchema) (name := colName)
            (ColType := α)) ++ rest) := by
        simpa [hdb] using hperm
      have happ : [] = pair.subDB.skipNullColumn
          (FindCol.proof (RowSchema := RowSchema) (name := colName)
            (ColType := α)) ++ rest :=
        List.Perm.nil_eq hp'
      have hsub : pair.subDB.skipNullColumn
          (FindCol.proof (RowSchema := RowSchema) (name := colName)
            (ColType := α)) = [] := by
        cases hs : pair.subDB.skipNullColumn
            (FindCol.proof (RowSchema := RowSchema) (name := colName)
              (ColType := α)) with
        | nil => rfl
        | cons a l => simp [hs] at happ
      exact hne hsub
    exact hdbne h

noncomputable def triple {RowSchema : Schema} (colName : ColName) {α : Type}
    [Field α] [FindCol RowSchema colName α] :
    DecompTriple RowSchema (AggSchema α) (RecombineSchema α) where
  agg := aggregator (RowSchema := RowSchema) colName (α := α)
  recombine := fun {KeySchema} => compact_list (KeySchema := KeySchema) (α := α)
  rel := null_iff_empty (α := α)
  decomp := by
    intro KeySchema inst key db
    simp [null_iff_empty, compact_list, globalCell]
    have hcv := compactValues_eq (RowSchema := RowSchema)
      (KeySchema := KeySchema) (colName := colName) (α := α) key db
    rw [hcv]
    change runExpr (Expr.avg colName : Expr (Database RowSchema) α) db = none ↔
      ((Database.groupBy key db).map
        (fun pair => runExpr (Expr.avg colName : Expr (Database RowSchema) α)
          pair.subDB)).filterMap id = []
    rw [avg_none_iff]
    exact (filterMap_avg_empty_iff (RowSchema := RowSchema)
      (KeySchema := KeySchema) (colName := colName) (α := α) key db).symm

theorem replace_regr_avgx_compact_list_null_iff_empty
    {PreInput : Type} {RowSchema KeySchema : Schema} (colName : ColName)
    {α : Type} [Field α] [FindCol RowSchema colName α]
    [DecidableEq (Row KeySchema)]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    null_iff_empty (α := α)
      (runExpr (aggregator (RowSchema := RowSchema) colName (α := α))
        (runPipeline pre input))
      (compact_list (KeySchema := KeySchema) (α := α)
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp
              (DFOp.agg (aggregator (RowSchema := RowSchema) colName (α := α)))
              Pipeline.nil))
          input)) := by
  exact (triple (RowSchema := RowSchema) colName (α := α)).replace key pre input

end RegrAvgxCompactList
