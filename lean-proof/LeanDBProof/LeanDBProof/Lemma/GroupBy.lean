import LeanDBProof.Lemma.ListUtil

namespace LeanDBProof

/-! # GroupBy structural lemmas

  Generic, aggregation-agnostic facts about `Database.groupBy` and
  `Database.skipNullColumn`, parameterised over `key` (and, where
  relevant, a projection `f`). They describe how `groupBy` partitions
  the input database — as a permutation, a subset/cover partition, and
  a `filterMap`/`flatten` bridge — without committing to any particular
  aggregation. Per-operation decomposition identities (sum / product /
  min / max / count / distinct-count / pooled-mean bounds / boolean
  and-or) are intentionally *not* kept here: each corollary that needs
  one assembles it from these structural lemmas in its own file. -/

/-! ## 1. GroupBy permutation: db is a permutation of the flatMap of subDBs

  Stronger than the subset+super partition (§2) combined: pins down
  multiplicity, not just membership. Enables one-line `Perm.sum_eq`
  / `Perm.length_eq` / `Perm.prod_eq` etc. at the caller. -/

theorem Database.groupBy_perm
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    ((Database.groupBy key db).flatMap (·.subDB)).Perm db := by
  unfold Database.groupBy
  rw [List.flatMap_map]
  exact List.dedup_flatMap_filter_self_perm db key

/-! ## 2. groupBy partition: rows in any group's subDB are in the input db
    (and dually, every db row reaches some group's subDB).

  Under the `filter+dedup` definition, both directions are short:
  membership in a pair's subDB is membership in `db.filter ...`, which
  by `List.mem_filter` is membership in db plus a key match. -/

/-- `groupBy` partition (subset direction): every row in any group's
    `subDB` is a row of the original input database. -/
theorem Database.groupBy_subDB_subset
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    ∀ (pair : KeyDBPair KeySchema RowSchema),
      pair ∈ Database.groupBy key db →
      ∀ (r : Row RowSchema), r ∈ pair.subDB → r ∈ db := by
  intro pair hpair r hr
  unfold Database.groupBy at hpair
  rcases List.mem_map.mp hpair with ⟨_, _, rfl⟩
  exact (List.mem_filter.mp hr).1

/-- `groupBy` partition (super direction): every row in the input
    database ends up in some group's `subDB`. Dual of
    `Database.groupBy_subDB_subset`. -/
theorem Database.groupBy_subDB_super {RowSchema KeySchema : Schema}
    [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    ∀ r ∈ db, ∃ pair ∈ Database.groupBy key db, r ∈ pair.subDB := by
  intro r hr
  refine ⟨⟨key r, db.filter (fun r' => key r' = key r)⟩, ?_, ?_⟩
  · unfold Database.groupBy
    apply List.mem_map_of_mem
    exact List.mem_dedup.mpr (List.mem_map_of_mem hr)
  · refine List.mem_filter.mpr ⟨hr, ?_⟩
    simp

/-! ### Structural facts about pairs in `groupBy`

  Project-natural facts that follow trivially from the `filter+dedup`
  definition. Exposed as named lemmas so callers don't have to
  `unfold Database.groupBy` and re-derive them on every use. -/

/-- Each pair's `subDB` is exactly `db.filter (key · = pair.key)`. -/
theorem Database.groupBy_subDB_eq_filter
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    ∀ pair ∈ Database.groupBy key db,
      pair.subDB = db.filter (fun r => key r = pair.key) := by
  intro pair hpair
  unfold Database.groupBy at hpair
  rcases List.mem_map.mp hpair with ⟨_, _, rfl⟩
  rfl

/-- Every row in a pair's `subDB` has `key r = pair.key`. -/
theorem Database.groupBy_pair_key_consistent
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    ∀ pair ∈ Database.groupBy key db, ∀ r ∈ pair.subDB,
      key r = pair.key := by
  intro pair hpair r hr
  rw [Database.groupBy_subDB_eq_filter key db pair hpair] at hr
  exact of_decide_eq_true (List.mem_filter.mp hr).2

/-- Pair keys in `groupBy` result are pairwise distinct. -/
theorem Database.groupBy_keys_nodup
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    ((Database.groupBy key db).map (·.key)).Nodup := by
  unfold Database.groupBy
  rw [List.map_map]
  change ((db.map key).dedup.map id).Nodup
  rw [List.map_id]
  exact List.nodup_dedup _

/-- Number of groups equals number of distinct keys. -/
theorem Database.groupBy_length_eq_dedup_length
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    (Database.groupBy key db).length = (db.map key).dedup.length := by
  unfold Database.groupBy
  rw [List.length_map]

/-- Pairs with distinct keys have disjoint subDBs (no shared row). -/
theorem Database.groupBy_subDB_pairwise_disjoint
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    (key : Row RowSchema → Row KeySchema) (db : Database RowSchema) :
    ∀ p₁ ∈ Database.groupBy key db, ∀ p₂ ∈ Database.groupBy key db,
      p₁.key ≠ p₂.key → ∀ r, r ∈ p₁.subDB → r ∉ p₂.subDB := by
  intro p₁ hp₁ p₂ hp₂ hne r hr_in_1 hr_in_2
  exact hne ((Database.groupBy_pair_key_consistent key db p₁ hp₁ r hr_in_1).symm.trans
    (Database.groupBy_pair_key_consistent key db p₂ hp₂ r hr_in_2))

/-! ## 3. GroupBy + filterMap bridge

  Bridges the per-group `filterMap id` view and the global
  `filterMap id` view of the partition produced by `Database.groupBy`.
  Op-agnostic: `f` is an arbitrary `Option`-valued projection, so any
  `filterMap`-based aggregation can build its decomposition on top. -/

theorem Database.groupBy_flatMap_filterMap_eq
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {α : Type _}
    (key : Row RowSchema → Row KeySchema) (f : Row RowSchema → Option α)
    (db : Database RowSchema) :
    (((Database.groupBy key db).flatMap (·.subDB)).map f).filterMap id
      = ((Database.groupBy key db).map
          (fun p => (p.subDB.map f).filterMap id)).flatten := by
  rw [List.flatMap_def, List.map_flatten, List.map_map]
  rw [List.filterMap_flatten, List.map_map]
  rfl

/-! ## 4. skipNullColumn helpers

  `skipNullColumn` is the canonical "throw away null cells, keep the
  rest" view used by min / max / cutoff / variance / etc. -/

/-- Skip-null projection of a database equals the result of taking the
    `Row.getCol`-projection over the same column. Algebraic shorthand
    used to lift `groupBy_perm` into `skipNullColumn`-form. -/
theorem Database.skipNullColumn_eq {S : Schema}
    {name : ColName} {α : Type} (db : Database S)
    (proof : ColumnRef S name α) :
    db.skipNullColumn proof = (db.map (Row.getCol proof)).filterMap id := rfl

/-- `D.skipNullColumn` is a permutation of the concatenation of per-
    group `skipNullColumn`s. Direct lift of `groupBy_perm` through the
    `map (Row.getCol proof)` and `filterMap id` operations. -/
theorem Database.skipNullColumn_groupBy_perm
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {name : ColName} {α : Type}
    (proof : ColumnRef RowSchema name α)
    (key : Row RowSchema → Row KeySchema)
    (db : Database RowSchema) :
    (((Database.groupBy key db).map
        (fun pair => pair.subDB.skipNullColumn proof)).flatten).Perm
      (db.skipNullColumn proof) := by
  -- Per-group `skipNullColumn` unfolds to `map (Row.getCol) |>.filterMap id`.
  -- After unfolding both sides, this is `groupBy_flatMap_filterMap_eq`'s
  -- RHS lifted through `Perm` from `groupBy_perm`.
  have h_perm := ((Database.groupBy_perm key db).map
    (Row.getCol proof)).filterMap id
  rw [Database.groupBy_flatMap_filterMap_eq] at h_perm
  exact h_perm

/-! ## 5. skipNullColumn perm-split

  `List.fold1_partial_absorb` (idempotent absorption) lives in
  `Lemma/ListUtil.lean §8`. The DB-level companion below witnesses
  `db.skipNullColumn` as a permutation of `pair.skipNullColumn ++ rest`
  for any `pair` in `groupBy`, enabling absorption arguments at the
  DB level. -/

/-- For any `pair ∈ groupBy key db`, `db.skipNullColumn` is a permutation
    of `pair.subDB.skipNullColumn ++ rest` for some `rest`. Built by
    `mem_iff_append`-splitting `groupBy` then commuting the matching
    flatten chunk to the front. -/
theorem Database.exists_perm_skipNull_pair_append
    {RowSchema KeySchema : Schema} [DecidableEq (Row KeySchema)]
    {name : ColName} {α : Type}
    (proof : ColumnRef RowSchema name α)
    (key : Row RowSchema → Row KeySchema)
    (db : Database RowSchema)
    {pair : KeyDBPair KeySchema RowSchema}
    (h_pair_in : pair ∈ Database.groupBy key db) :
    ∃ rest, (db.skipNullColumn proof).Perm
            (pair.subDB.skipNullColumn proof ++ rest) := by
  -- Split groupBy into a prefix++pair::suffix decomposition.
  rcases _root_.List.append_of_mem h_pair_in with ⟨pre, suf, h_split⟩
  -- Lift through map and flatten.
  set skip := fun (p : KeyDBPair KeySchema RowSchema) =>
    p.subDB.skipNullColumn proof
  have h_flat_eq :
      ((Database.groupBy key db).map skip).flatten
        = (pre.map skip).flatten ++ skip pair ++ (suf.map skip).flatten := by
    rw [h_split]
    simp [_root_.List.map_append, _root_.List.flatten_append, skip]
  -- skipNullColumn_groupBy_perm gives flatten ~ db.skipNull (other dir).
  have h_perm_back : (db.skipNullColumn proof).Perm
      ((pre.map skip).flatten ++ skip pair ++ (suf.map skip).flatten) := by
    have := (Database.skipNullColumn_groupBy_perm proof key db).symm
    rw [h_flat_eq] at this
    exact this
  -- Rearrange via `(A ++ S) ++ B ~ (S ++ A) ++ B = S ++ (A ++ B)`.
  refine ⟨(pre.map skip).flatten ++ (suf.map skip).flatten, ?_⟩
  refine h_perm_back.trans ?_
  have h_swap : ((pre.map skip).flatten ++ skip pair).Perm
                (skip pair ++ (pre.map skip).flatten) :=
    _root_.List.perm_append_comm
  have h_app : (((pre.map skip).flatten ++ skip pair) ++
                  (suf.map skip).flatten).Perm
               ((skip pair ++ (pre.map skip).flatten) ++
                  (suf.map skip).flatten) :=
    h_swap.append_right _
  refine h_app.trans ?_
  rw [_root_.List.append_assoc]

end LeanDBProof
