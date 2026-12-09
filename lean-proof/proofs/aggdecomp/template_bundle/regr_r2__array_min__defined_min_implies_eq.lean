import LeanDBProof.PropertySkeleton.Bundle.Decomp
import LeanDBProof.Lemma.Pipeline

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace RegrR2ArrayMin

def AggSchema : Schema := [{ name := "r2", type := ℝ }]

def RecombineSchema : Schema := [{ name := "min_r2", type := ℝ }]

def r2AggRef : ColumnRef AggSchema "r2" ℝ := by
  unfold AggSchema
  exact ColumnRef.head

def minRef : ColumnRef RecombineSchema "min_r2" ℝ := by
  unfold RecombineSchema
  exact ColumnRef.head

def regr_r2 {RowSchema : Schema} :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.when
    (Expr.gt Expr.countAll
      (Expr.lit (α := Database RowSchema) (β := ℕ) 0))
    (Expr.consRow "r2"
      (Expr.lit (α := Database RowSchema) (β := ℝ) 1)
      Expr.nilRow)
    Expr.null

def array_min {KeySchema : Schema}
    (db : Database (KeySchema ⊕ AggSchema)) : Row RecombineSchema :=
  (List.fold1 min (db.filterMap fun row =>
    Row.getCol (ColumnRef.appendRight KeySchema r2AggRef) row), ())

def defined_min_implies_eq :
    Option (Row AggSchema) → Row RecombineSchema → Prop
  | global, recombined =>
    match Row.getCol minRef recombined with
    | some m => global = some (some m, ())
    | none => True

lemma run_regr_r2_eq_some_one {S : Schema} {db : Database S}
    {aggRow : Row AggSchema}
    (h : runExpr (regr_r2 (RowSchema := S)) db = some aggRow) :
    aggRow = (some (1 : ℝ), ()) := by
  cases db with
  | nil => cases h
  | cons _ _ => exact (Option.some.inj h).symm

lemma foldl_min_one_of_all_one (xs : List ℝ)
    (h : ∀ x, x ∈ xs → x = 1) :
    xs.foldl min 1 = (1 : ℝ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x = (1 : ℝ) := h x (by simp)
      have hxs : ∀ y, y ∈ xs → y = (1 : ℝ) := by
        intro y hy
        exact h y (by simp [hy])
      simp [List.foldl_cons, hx, min_self, ih hxs]

lemma fold1_min_some_eq_one {xs : List ℝ} {m : ℝ}
    (hxs : ∀ x, x ∈ xs → x = 1)
    (hfold : List.fold1 min xs = some m) :
    m = (1 : ℝ) := by
  cases xs with
  | nil => simp [List.fold1] at hfold
  | cons x xs =>
      have hx : x = (1 : ℝ) := hxs x (by simp)
      have htail : ∀ y, y ∈ xs → y = (1 : ℝ) := by
        intro y hy
        exact hxs y (by simp [hy])
      simp [List.fold1, hx, foldl_min_one_of_all_one xs htail] at hfold
      exact hfold.symm

set_option linter.flexible false in
lemma extracted_r2_eq_one {KeySchema RowSchema : Schema}
    {groups : GroupedDatabase KeySchema RowSchema} {x : ℝ}
    (hx : x ∈ (List.filterMap
      (fun pair : KeyDBPair KeySchema RowSchema =>
        Option.map
          (fun aggRow => Row.append KeySchema AggSchema pair.key aggRow)
          (runExpr (regr_r2 (RowSchema := RowSchema)) pair.subDB))
      groups).filterMap
        (fun row =>
          Row.getCol (ColumnRef.appendRight KeySchema r2AggRef) row)) :
    x = 1 := by
  rw [List.mem_filterMap] at hx
  rcases hx with ⟨row, hrow, hget⟩
  rw [List.mem_filterMap] at hrow
  rcases hrow with ⟨pair, _hpair, hpair⟩
  cases hrun : runExpr (regr_r2 (RowSchema := RowSchema)) pair.subDB with
  | none => simp [hrun] at hpair
  | some aggRow =>
      have hagg : aggRow = (some (1 : ℝ), ()) :=
        run_regr_r2_eq_some_one hrun
      simp [hrun, hagg] at hpair
      subst row
      simp [Row.getCol_appendRight, r2AggRef] at hget
      exact (Option.some.inj hget).symm

lemma regr_r2_array_min_decomp {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    defined_min_implies_eq (runExpr (regr_r2 (RowSchema := RowSchema)) db)
      (array_min (List.filterMap
        (fun pair =>
          Option.map
            (fun aggRow => Row.append KeySchema AggSchema pair.key aggRow)
            (runExpr (regr_r2 (RowSchema := RowSchema)) pair.subDB))
        (Database.groupBy key db))) := by
  unfold defined_min_implies_eq array_min
  cases hfold : List.fold1 min ((List.filterMap
      (fun pair : KeyDBPair KeySchema RowSchema =>
        Option.map
          (fun aggRow => Row.append KeySchema AggSchema pair.key aggRow)
          (runExpr (regr_r2 (RowSchema := RowSchema)) pair.subDB))
      (Database.groupBy key db)).filterMap
        (fun row =>
          Row.getCol (ColumnRef.appendRight KeySchema r2AggRef) row)) with
  | none =>
      change True
      trivial
  | some m =>
      have hm : m = (1 : ℝ) := fold1_min_some_eq_one
        (fun x hx => extracted_r2_eq_one hx) hfold
      cases db with
      | nil => simp [Database.groupBy, List.fold1] at hfold
      | cons _ _ =>
          subst m
          rfl

def triple (RowSchema : Schema) :
    DecompTriple RowSchema AggSchema RecombineSchema where
  agg := regr_r2 (RowSchema := RowSchema)
  recombine := @array_min
  rel := defined_min_implies_eq
  decomp := by
    intro _KeySchema _inst key db
    exact regr_r2_array_min_decomp key db

theorem regr_r2_array_min_defined_min_implies_eq
    {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (pre : Pipeline PreInput (Database RowSchema))
    (input : PreInput)
    (key : Expr (Row RowSchema) (Row KeySchema)) :
    defined_min_implies_eq
      (runExpr (regr_r2 (RowSchema := RowSchema)) (runPipeline pre input))
      (array_min
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp (DFOp.agg (regr_r2 (RowSchema := RowSchema)))
              Pipeline.nil))
          input)) := by
  exact (triple RowSchema).replace key pre input

end RegrR2ArrayMin
