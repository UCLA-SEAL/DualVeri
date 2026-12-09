import LeanDBProof.Basic
import LeanDBProof.Lemma.GroupBy
import LeanDBProof.PropertySkeleton.Bundle.Decomp

open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

namespace RegrCountArrayMaxGeq

abbrev AggSchema : Schema := [⟨"regr_count", Nat⟩]
abbrev RecombineSchema : Schema := [⟨"array_max", Nat⟩]

def regrCountSelf
    (colName : ColName) {RowSchema : Schema} {α : Type}
    [FindCol RowSchema colName α] :
    Expr (Database RowSchema) (Row AggSchema) :=
  Expr.consRow "regr_count"
    (Expr.pairwiseAgg (RowSchema := RowSchema) colName colName
      (fun _ _ : α => (1 : Nat)))
    Expr.nilRow

def arrayMaxRecombine {KeySchema : Schema}
    (db : Database (KeySchema ⊕ AggSchema)) : Row RecombineSchema :=
  (List.max? (db.filterMap (fun row =>
    Row.getCol (ColumnRef.appendRight KeySchema (ColumnRef.head)) row)), ())

def geqRel : Option (Row AggSchema) → Row RecombineSchema → Prop
  | none, _ => True
  | some global, recombined =>
      match global.1, recombined.1 with
      | some g, some m => m ≤ g
      | _, _ => True

lemma pairwise_same_one_sum_direct
    {S : Schema} {name : ColName} {α : Type} [FindCol S name α]
    (db : Database S) :
    (List.filterMap
        (fun row =>
          (Row.getCol
            (FindCol.proof (RowSchema := S) (name := name)
              (ColType := α)) row).bind fun _ =>
            (Row.getCol
              (FindCol.proof (RowSchema := S) (name := name)
                (ColType := α)) row).bind fun _ => some (1 : Nat))
        db).sum =
      (db.skipNullColumn
        (FindCol.proof (RowSchema := S) (name := name)
          (ColType := α))).length := by
  induction db with
  | nil => simp [Database.skipNullColumn]
  | cons row rows ih =>
      cases h : Row.getCol
          (FindCol.proof (RowSchema := S) (name := name)
            (ColType := α)) row with
      | none => simpa [Database.skipNullColumn, h] using ih
      | some v => simp [Database.skipNullColumn, h, ih, Nat.add_comm]

lemma pairwise_same_one_sum
    {S : Schema} {name : ColName} {α : Type} [FindCol S name α]
    (db : Database S) :
    (List.filterMap id
      (List.map
        (fun row =>
          (Row.getCol
            (FindCol.proof (RowSchema := S) (name := name)
              (ColType := α)) row).bind fun _ =>
            (Row.getCol
              (FindCol.proof (RowSchema := S) (name := name)
                (ColType := α)) row).bind fun _ => some (1 : Nat))
        db)).sum =
      (db.skipNullColumn
        (FindCol.proof (RowSchema := S) (name := name)
          (ColType := α))).length := by
  simpa using pairwise_same_one_sum_direct (S := S) (name := name)
    (α := α) db

lemma foldl_max_le {xs : List Nat} {n acc : Nat}
    (hacc : acc ≤ n) (hxs : ∀ x ∈ xs, x ≤ n) :
    xs.foldl max acc ≤ n := by
  induction xs generalizing acc with
  | nil => simpa using hacc
  | cons x xs ih =>
      simp only [List.mem_cons] at hxs
      exact ih (max_le hacc (hxs x (Or.inl rfl))) (by
        intro y hy
        exact hxs y (Or.inr hy))

lemma max?_le_of_forall {xs : List Nat} {n m : Nat}
    (hxs : ∀ x ∈ xs, x ≤ n) (hm : xs.max? = some m) : m ≤ n := by
  cases xs with
  | nil => simp at hm
  | cons x xs =>
      change some (xs.foldl max x) = some m at hm
      injection hm with hm'
      rw [← hm']
      exact foldl_max_le (hxs x (by simp)) (by
        intro y hy
        exact hxs y (by simp [hy]))

lemma group_count_le_global
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {name : ColName} {α : Type} [FindCol RowSchema name α]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema)
    {pair : KeyDBPair KeySchema RowSchema}
    (hpair : pair ∈ Database.groupBy key db) :
    (pair.subDB.skipNullColumn
      (FindCol.proof (RowSchema := RowSchema) (name := name)
        (ColType := α))).length ≤
    (db.skipNullColumn
      (FindCol.proof (RowSchema := RowSchema) (name := name)
        (ColType := α))).length := by
  obtain ⟨rest, hperm⟩ := Database.exists_perm_skipNull_pair_append
    (FindCol.proof (RowSchema := RowSchema) (name := name)
      (ColType := α)) key db hpair
  rw [hperm.length_eq]
  simp

lemma get_count_append (KeySchema : Schema) (keyRow : Row KeySchema)
    (count : Option Nat) :
    Row.getCol (ColumnRef.appendRight KeySchema (ColumnRef.head))
      (Row.append KeySchema AggSchema keyRow (count, ())) = count := by
  induction KeySchema with
  | nil => rfl
  | cons c rest ih =>
      cases keyRow with
      | mk head tail => exact ih tail

def triple (colName : ColName) {RowSchema : Schema} {α : Type}
    [FindCol RowSchema colName α] :
    DecompTriple RowSchema AggSchema RecombineSchema where
  agg := regrCountSelf (RowSchema := RowSchema) (α := α) colName
  recombine := fun {KeySchema} db => arrayMaxRecombine db
  rel := geqRel
  decomp := by
    intro KeySchema inst key db
    unfold geqRel arrayMaxRecombine regrCountSelf
    dsimp [runExpr]
    rw [pairwise_same_one_sum (S := RowSchema) (name := colName)
      (α := α) db]
    set vals := List.filterMap
        (fun row => Row.getCol (ColumnRef.appendRight KeySchema
          ColumnRef.head) row)
        (List.filterMap
          (fun pair =>
            some (Row.append KeySchema AggSchema pair.key
              (some
                (List.filterMap id
                  (List.map
                    (fun row =>
                      (Row.getCol
                        (FindCol.proof (RowSchema := RowSchema)
                          (name := colName) (ColType := α)) row).bind
                        fun _ =>
                          (Row.getCol
                            (FindCol.proof (RowSchema := RowSchema)
                              (name := colName) (ColType := α)) row).bind
                            fun _ => some (1 : Nat))
                    pair.subDB)).sum, ())))
          (Database.groupBy key db)) with hvals
    cases hmax : vals.max? with
    | none => trivial
    | some m =>
        apply max?_le_of_forall (hm := hmax)
        intro x hx
        rw [hvals, List.mem_filterMap] at hx
        obtain ⟨row, hrow, hget⟩ := hx
        rw [List.mem_filterMap] at hrow
        obtain ⟨pair, hpair, hroweq⟩ := hrow
        injection hroweq with hroweq'
        subst row
        rw [get_count_append] at hget
        cases hget
        rw [pairwise_same_one_sum (S := RowSchema) (name := colName)
          (α := α) pair.subDB]
        exact group_count_le_global (name := colName) (α := α) key db hpair

theorem regr_count_array_max_geq
    {PreInput : Type} {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)] (colName : ColName) {α : Type}
    [FindCol RowSchema colName α]
    (key : Expr (Row RowSchema) (Row KeySchema))
    (pre : Pipeline PreInput (Database RowSchema)) (input : PreInput) :
    geqRel
      (runExpr (regrCountSelf (RowSchema := RowSchema) (α := α) colName)
        (runPipeline pre input))
      (arrayMaxRecombine
        (runPipeline
          (pre +++ Pipeline.consOp (DFOp.groupBy key)
            (Pipeline.consOp
              (DFOp.agg
                (regrCountSelf (RowSchema := RowSchema) (α := α) colName))
              Pipeline.nil))
          input)) := by
  exact (triple (RowSchema := RowSchema) (α := α) colName).replace key pre
    input

end RegrCountArrayMaxGeq
