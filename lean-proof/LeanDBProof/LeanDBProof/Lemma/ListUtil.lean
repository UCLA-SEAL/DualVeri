import LeanDBProof.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace LeanDBProof

/-! # Pure List / Nat / Rat utility lemmas

  Generic over typeclass constraints (`AddCommMonoid`, `LinearOrder`,
  `[BEq] [LawfulBEq]`, `Std.Associative` / `Std.Commutative` /
  `Std.IdempotentOp`, etc.) so they work for `Nat`, `Rat`, `Real`, and
  any other instance. No DB / pipeline dependencies. -/

/-! ## 1. Sum / map distributivity -/

/-- Distributivity: `Σ (c * f xᵢ) = c * Σ f xᵢ` over any
    non-unital non-associative semiring `β`. -/
theorem List.sum_map_const_mul {α β : Type} [NonUnitalNonAssocSemiring β]
    (l : List α) (f : α → β) (c : β) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
    show c * f _ + (rest.map (fun x => c * f x)).sum
       = c * (f _ + (rest.map f).sum)
    rw [ih, mul_add]

/-- Sum distributes over `+` inside a `map`. -/
theorem List.sum_map_add {α β : Type} [AddCommMonoid β]
    (l : List α) (f g : α → β) :
    (l.map (fun x => f x + g x)).sum
      = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ rest ih =>
    show f _ + g _ + (rest.map (fun x => f x + g x)).sum
       = (f _ + (rest.map f).sum) + (g _ + (rest.map g).sum)
    rw [ih]
    rw [add_add_add_comm]

/-- Pointwise comparison lifts to sums of mapped lists. -/
theorem List.sum_map_le_sum_map {α β : Type} [AddCommMonoid β]
    [PartialOrder β] [CovariantClass β β (· + ·) (· ≤ ·)]
    [CovariantClass β β (Function.swap (· + ·)) (· ≤ ·)]
    (l : List α) (f g : α → β) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_refl 0
  | cons a rest ih =>
    show f a + (rest.map f).sum ≤ g a + (rest.map g).sum
    apply add_le_add
    · exact h a List.mem_cons_self
    · exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Cast of a sum of `Nat`s equals the sum of casts. -/
theorem List.sum_natCast {α β : Type} [AddCommMonoidWithOne β]
    (l : List α) (f : α → Nat) :
    (((l.map f).sum : Nat) : β)
      = (l.map (fun x => ((f x : Nat) : β))).sum := by
  induction l with
  | nil => simp
  | cons hd rest ih =>
    show (((f hd + (rest.map f).sum : Nat) : β))
        = (f hd : β) + (rest.map (fun x => ((f x : Nat) : β))).sum
    push_cast
    rw [_root_.List.map_map]
    rfl

/-! ## 2. foldl-min / foldl-max bounds and membership over `[LinearOrder α]` -/

/-- `foldl min` on a list never exceeds its accumulator. -/
theorem List.foldl_min_le_acc {α : Type} [LinearOrder α] :
    ∀ (xs : List α) (acc : α), xs.foldl min acc ≤ acc
  | [],         _   => le_refl _
  | x :: rest,  acc => by
    show rest.foldl min (min acc x) ≤ acc
    exact le_trans (List.foldl_min_le_acc rest (min acc x))
      (min_le_left acc x)

/-- Every element of `acc :: xs` is ≥ `xs.foldl min acc`. -/
theorem List.foldl_min_le_of_mem {α : Type} [LinearOrder α] :
    ∀ (xs : List α) (acc x : α),
      x ∈ acc :: xs → xs.foldl min acc ≤ x
  | [],         acc, x, hx => by
    rcases _root_.List.mem_cons.mp hx with h_eq | h_in
    · subst h_eq; exact le_refl _
    · exact absurd h_in _root_.List.not_mem_nil
  | y :: rest,  acc, x, hx => by
    show rest.foldl min (min acc y) ≤ x
    rcases _root_.List.mem_cons.mp hx with h_eq | h_in
    · rw [h_eq]
      exact le_trans (List.foldl_min_le_acc rest (min acc y))
        (min_le_left acc y)
    · rcases _root_.List.mem_cons.mp h_in with h_eq2 | h_in_rest
      · rw [h_eq2]
        exact le_trans (List.foldl_min_le_acc rest (min acc y))
          (min_le_right acc y)
      · exact List.foldl_min_le_of_mem rest (min acc y) x
          (_root_.List.mem_cons_of_mem _ h_in_rest)

/-- `xs.foldl min acc ∈ acc :: xs`. -/
theorem List.foldl_min_mem {α : Type} [LinearOrder α] :
    ∀ (xs : List α) (acc : α), xs.foldl min acc ∈ acc :: xs
  | [],         _   => by simp
  | y :: rest,  acc => by
    show rest.foldl min (min acc y) ∈ acc :: y :: rest
    have h_step : rest.foldl min (min acc y) ∈ (min acc y) :: rest :=
      List.foldl_min_mem rest (min acc y)
    rcases _root_.List.mem_cons.mp h_step with h_eq | h_in_tl
    · by_cases h_le : acc ≤ y
      · have : min acc y = acc := min_eq_left h_le
        rw [h_eq, this]; simp
      · push_neg at h_le
        have : min acc y = y := min_eq_right (le_of_lt h_le)
        rw [h_eq, this]; simp
    · simp [h_in_tl]

/-- `foldl max` on a list is at least the accumulator. -/
theorem List.foldl_max_ge_acc {α : Type} [LinearOrder α] :
    ∀ (xs : List α) (acc : α), acc ≤ xs.foldl max acc
  | [],         _   => le_refl _
  | x :: rest,  acc => by
    show acc ≤ rest.foldl max (max acc x)
    exact le_trans (le_max_left acc x)
      (List.foldl_max_ge_acc rest (max acc x))

/-- Every element of `acc :: xs` is ≤ `xs.foldl max acc`. -/
theorem List.foldl_max_ge_of_mem {α : Type} [LinearOrder α] :
    ∀ (xs : List α) (acc x : α),
      x ∈ acc :: xs → x ≤ xs.foldl max acc
  | [],         acc, x, hx => by
    rcases _root_.List.mem_cons.mp hx with h_eq | h_in
    · subst h_eq; exact le_refl _
    · exact absurd h_in _root_.List.not_mem_nil
  | y :: rest,  acc, x, hx => by
    show x ≤ rest.foldl max (max acc y)
    rcases _root_.List.mem_cons.mp hx with h_eq | h_in
    · rw [h_eq]
      exact le_trans (le_max_left acc y)
        (List.foldl_max_ge_acc rest (max acc y))
    · rcases _root_.List.mem_cons.mp h_in with h_eq2 | h_in_rest
      · rw [h_eq2]
        exact le_trans (le_max_right acc y)
          (List.foldl_max_ge_acc rest (max acc y))
      · exact List.foldl_max_ge_of_mem rest (max acc y) x
          (_root_.List.mem_cons_of_mem _ h_in_rest)

/-- `xs.foldl max acc ∈ acc :: xs`. -/
theorem List.foldl_max_mem {α : Type} [LinearOrder α] :
    ∀ (xs : List α) (acc : α), xs.foldl max acc ∈ acc :: xs
  | [],         _   => by simp
  | y :: rest,  acc => by
    show rest.foldl max (max acc y) ∈ acc :: y :: rest
    have h_step : rest.foldl max (max acc y) ∈ (max acc y) :: rest :=
      List.foldl_max_mem rest (max acc y)
    rcases _root_.List.mem_cons.mp h_step with h_eq | h_in_tl
    · by_cases h_le : acc ≤ y
      · have : max acc y = y := max_eq_right h_le
        rw [h_eq, this]; simp
      · push_neg at h_le
        have : max acc y = acc := max_eq_left (le_of_lt h_le)
        rw [h_eq, this]; simp
    · simp [h_in_tl]

/-- If every element of `l` is bounded above by `M` and the seed is too,
    then `l.foldl max s` is bounded above by `M`. Dual of
    `foldl_max_ge_of_mem` (which bounds each element below the foldl). -/
theorem List.foldl_max_le_of_all {α : Type} [LinearOrder α] :
    ∀ (l : List α) (s M : α),
      s ≤ M → (∀ y ∈ l, y ≤ M) → l.foldl max s ≤ M
  | [],         s, _, hs, _    => hs
  | hd :: tl,   s, M, hs, hbnd => by
    show tl.foldl max (max s hd) ≤ M
    apply List.foldl_max_le_of_all tl (max s hd) M
    · exact max_le hs (hbnd hd _root_.List.mem_cons_self)
    · intro y hy; exact hbnd y (_root_.List.mem_cons_of_mem _ hy)

/-- Mirror of `foldl_max_le_of_all`: if every element of `l` is bounded
    below by `m` and the seed is too, then `l.foldl min s` is bounded
    below by `m`. -/
theorem List.foldl_min_ge_of_all {α : Type} [LinearOrder α] :
    ∀ (l : List α) (s m : α),
      m ≤ s → (∀ y ∈ l, m ≤ y) → m ≤ l.foldl min s
  | [],         s, _, hs, _    => hs
  | hd :: tl,   s, m, hs, hbnd => by
    show m ≤ tl.foldl min (min s hd)
    apply List.foldl_min_ge_of_all tl (min s hd) m
    · exact le_min hs (hbnd hd _root_.List.mem_cons_self)
    · intro y hy; exact hbnd y (_root_.List.mem_cons_of_mem _ hy)

/-! ## 3. filterMap-of-`Option` ↔ `getD identity` bridges (Bool / countP / flatten)

  Bridge a "skip-null" view of `List (Option β)` (via `filterMap id`)
  to a "default-on-null" view (via `(·.getD identity)`). The Bool
  variants below are concrete (`true` is the AND identity, `false`
  the OR identity); Sum/Product variants need the monoid typeclass
  on the value and so are stated at the caller. -/

/-- Bool list: `all id` after `filterMap id` equals `all id` after
    `getD true`. Bridge for `bool_and` decompositions where `true`
    is the AND identity. -/
theorem List.all_filterMap_id_eq_all_getD (l : List (Option Bool)) :
    (l.filterMap id).all id = (l.map (fun o => o.getD true)).all id := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | none =>
          simp only [_root_.List.filterMap_cons, id_eq, _root_.List.map_cons,
                     Option.getD_none, _root_.List.all_cons, Bool.true_and]
          exact ih
      | some b =>
          simp only [_root_.List.filterMap_cons, id_eq, _root_.List.map_cons,
                     Option.getD_some, _root_.List.all_cons]
          exact congrArg (b && ·) ih

/-- Bool list: `any id` after `filterMap id` equals `any id` after
    `getD false`. Bridge for `bool_or` decompositions where `false`
    is the OR identity. -/
theorem List.any_filterMap_id_eq_any_getD (l : List (Option Bool)) :
    (l.filterMap id).any id = (l.map (fun o => o.getD false)).any id := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
      cases hd with
      | none =>
          simp only [_root_.List.filterMap_cons, id_eq, _root_.List.map_cons,
                     Option.getD_none, _root_.List.any_cons, Bool.false_or]
          exact ih
      | some b =>
          simp only [_root_.List.filterMap_cons, id_eq, _root_.List.map_cons,
                     Option.getD_some, _root_.List.any_cons]
          exact congrArg (b || ·) ih

/-- For a Bool list, `0 < L.countP id ↔ L.any id = true`. -/
theorem List.countP_id_pos_iff_any (L : List Bool) :
    0 < L.countP id ↔ L.any id = true := by
  rw [_root_.List.any_eq_true]
  induction L with
  | nil => simp
  | cons hd tl ih =>
    cases hd with
    | false => simp [ih]
    | true => simp

/-- `countP` of a flatten equals the sum of per-inner-list `countP`s. -/
theorem List.countP_flatten_eq_sum {α : Type} (p : α → Bool)
    (xss : List (List α)) :
    xss.flatten.countP p = (xss.map (·.countP p)).sum := by
  induction xss with
  | nil => simp
  | cons hd tl ih =>
    simp only [_root_.List.flatten_cons, _root_.List.countP_append,
               _root_.List.map_cons, _root_.List.sum_cons]
    rw [ih]

/-- For a list of lists `xss`, summing `f`-images over the flatten
    equals summing the per-inner-list sums. Generic over
    `[AddCommMonoid β]`. -/
theorem List.sum_map_flatten_eq_sum_per_list {α β : Type}
    [AddCommMonoid β] (xss : List (List α)) (f : α → β) :
    (xss.flatten.map f).sum = (xss.map (fun ys => (ys.map f).sum)).sum := by
  induction xss with
  | nil => rfl
  | cons hd tl ih =>
    simp only [_root_.List.flatten_cons, _root_.List.map_append,
               _root_.List.sum_append, _root_.List.map_cons,
               _root_.List.sum_cons]
    rw [ih]

/-- Predecessor map decreases sum strictly when sum is positive:
    `Σ (n_i - 1) < N` when `N = Σ n_i > 0`. -/
theorem List.sum_map_pred_lt_sum {l : List Nat} (h : 0 < l.sum) :
    (l.map (· - 1)).sum < l.sum := by
  induction l with
  | nil => simp at h
  | cons x rest ih =>
    simp only [List.sum_cons] at h
    by_cases hx : x = 0
    · -- x = 0: predecessor map's leading term is 0; recurse on rest.
      have h_rest_pos : 0 < rest.sum := by
        rw [hx, Nat.zero_add] at h; exact h
      have ih_rest := ih h_rest_pos
      show x - 1 + (rest.map (· - 1)).sum < x + rest.sum
      rw [hx]
      simp only [Nat.zero_sub, Nat.zero_add]
      exact ih_rest
    · -- x > 0: x - 1 < x; combine with weak bound on rest.
      have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
      have h_rest_le : (rest.map (· - 1)).sum ≤ rest.sum := by
        clear ih h
        induction rest with
        | nil => exact Nat.le_refl _
        | cons y ys ih2 =>
          show y - 1 + (ys.map (· - 1)).sum ≤ y + ys.sum
          exact Nat.add_le_add (Nat.sub_le _ _) ih2
      have h_x_sub_lt : x - 1 < x := Nat.sub_lt hx_pos Nat.one_pos
      show x - 1 + (rest.map (· - 1)).sum < x + rest.sum
      omega

/-! ## 4. Generic partition permutation

  Pure-`List` fact: any list is a permutation of the concatenation of
  its elements grouped by a key function. -/

/-- A list `l` is a permutation of `(l.map key).dedup.flatMap (fun k =>
    l.filter (key · = k))` — i.e. l rebuilt by partitioning on key
    values, in dedup'd-key order. -/
theorem List.dedup_flatMap_filter_self_perm
    {α β : Type*} [DecidableEq β]
    (l : List α) (key : α → β) :
    ((l.map key).dedup.flatMap
      (fun k => l.filter (fun a => key a = k))).Perm l := by
  induction l with
  | nil => simp
  | cons r rest ih =>
    by_cases hkr : key r ∈ rest.map key
    · -- Subcase A: key r already appears in rest, dedup drops the head.
      have hkr_dedup : key r ∈ (rest.map key).dedup := List.mem_dedup.mpr hkr
      rcases List.append_of_mem hkr_dedup with ⟨pre, post, hsplit⟩
      have h_nodup := List.nodup_dedup (rest.map key)
      rw [hsplit] at h_nodup
      have h_pre_ne : ∀ k ∈ pre, key r ≠ k := by
        intro k hk_pre h_eq
        subst h_eq
        exact (List.nodup_append.mp h_nodup).2.2
          (key r) hk_pre (key r) List.mem_cons_self rfl
      have h_post_ne : ∀ k ∈ post, key r ≠ k := by
        intro k hk_post h_eq
        subst h_eq
        exact ((List.nodup_cons.mp (List.nodup_append.mp h_nodup).2.1).1)
          hk_post
      simp only [List.map_cons, List.dedup_cons_of_mem hkr]
      rw [hsplit]
      simp only [List.flatMap_append, List.flatMap_cons]
      have h_filter_pre : ∀ k ∈ pre,
          (r :: rest).filter (fun a => key a = k)
            = rest.filter (fun a => key a = k) := fun k hk_pre => by
        have hne : ¬(key r = k) := h_pre_ne k hk_pre
        simp [hne]
      have h_filter_post : ∀ k ∈ post,
          (r :: rest).filter (fun a => key a = k)
            = rest.filter (fun a => key a = k) := fun k hk_post => by
        have hne : ¬(key r = k) := h_post_ne k hk_post
        simp [hne]
      rw [List.flatMap_congr h_filter_pre, List.flatMap_congr h_filter_post]
      have h_filter_mid :
          (r :: rest).filter (fun a => key a = key r)
            = r :: rest.filter (fun a => key a = key r) := by
        simp
      rw [h_filter_mid, List.cons_append]
      refine List.perm_middle.trans ?_
      refine List.Perm.cons r ?_
      rw [show pre.flatMap (fun k => rest.filter (fun a => key a = k)) ++
            (rest.filter (fun a => key a = key r) ++
              post.flatMap (fun k => rest.filter (fun a => key a = k)))
          = (rest.map key).dedup.flatMap
              (fun k => rest.filter (fun a => key a = k)) from by
        rw [hsplit, List.flatMap_append, List.flatMap_cons]]
      exact ih
    · -- Subcase B: key r is fresh in rest.
      simp only [List.map_cons, List.dedup_cons_of_notMem hkr,
                 List.flatMap_cons]
      have h_rest_filter : rest.filter (fun a => key a = key r) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs h_keq
        apply hkr
        rw [decide_eq_true_eq] at h_keq
        rw [← h_keq]
        exact List.mem_map_of_mem hs
      have h_filter_head :
          (r :: rest).filter (fun a => key a = key r) = [r] := by
        simp [h_rest_filter]
      have h_filter_tail : ∀ k ∈ (rest.map key).dedup,
          (r :: rest).filter (fun a => key a = k)
            = rest.filter (fun a => key a = k) := fun k hk_dedup => by
        have hk_in : k ∈ rest.map key := List.mem_dedup.mp hk_dedup
        have hne : ¬(key r = k) := fun h_eq => hkr (h_eq ▸ hk_in)
        simp [hne]
      rw [h_filter_head, List.flatMap_congr h_filter_tail]
      simp only [List.singleton_append]
      exact ih.cons r

/-! ## 5. eraseDups: Nodup, sub-additivity, Perm-invariance -/

/-- `eraseDups` produces a `Nodup` list. Termination via the
    `length_filter_le` measure on the recursive call. -/
theorem nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.Nodup
  | []      => by simp
  | a :: as => by
      rw [_root_.List.eraseDups_cons]
      have h_filter_lt :
          (as.filter (fun b => !(b == a))).length < (a :: as).length := by
        rw [_root_.List.length_cons]
        exact Nat.lt_succ_of_le (_root_.List.length_filter_le _ _)
      have ih : (as.filter (fun b => !(b == a))).eraseDups.Nodup :=
        nodup_eraseDups _
      refine _root_.List.nodup_cons.mpr ⟨?_, ih⟩
      intro h_in
      rw [_root_.List.mem_eraseDups, _root_.List.mem_filter] at h_in
      have h_neq : (!(a == a)) = true := h_in.2
      simp at h_neq
  termination_by l => l.length
  decreasing_by
    simp_wf
    have := _root_.List.length_filter_le (fun b => !b == a) as
    omega

/-- Sub-additivity of `eraseDups.length` over list concatenation. The
    LHS counts distinct elements across `L1 ++ L2`; the RHS sums
    per-list distinct counts and over-counts elements present in both. -/
theorem eraseDups_length_append_le {α : Type _} [BEq α] [LawfulBEq α]
    (L1 L2 : List α) :
    (L1 ++ L2).eraseDups.length
      ≤ L1.eraseDups.length + L2.eraseDups.length := by
  rw [_root_.List.eraseDups_append, _root_.List.length_append]
  -- `(L2.removeAll L1).eraseDups.length ≤ L2.eraseDups.length`:
  -- both `Nodup`, and the LHS membership is a subset of the RHS.
  apply Nat.add_le_add_left
  have h_nodup : (L2.removeAll L1).eraseDups.Nodup := nodup_eraseDups _
  have h_subset : (L2.removeAll L1).eraseDups ⊆ L2.eraseDups := by
    intro x hx
    rw [_root_.List.mem_eraseDups] at hx ⊢
    -- `removeAll L1` is `filter (·∉L1)` of L2, so x ∈ L2.
    have hfilter : x ∈ L2.filter (fun y => !(L1.elem y)) := by
      simpa [_root_.List.removeAll] using hx
    exact (_root_.List.mem_filter.mp hfilter).1
  exact (_root_.List.Nodup.subperm h_nodup h_subset).length_le

/-- `Perm`-invariance of `eraseDups.length`: two permutations of the
    same list have the same distinct-element count. Proof: each
    `eraseDups` is `Nodup`, and `Perm` preserves membership, so the
    two `eraseDups` lists are mutual subsets ⇒ both directions of
    `Subperm` ⇒ same length. -/
theorem Perm.eraseDups_length_eq {α : Type _} [BEq α] [LawfulBEq α]
    {l1 l2 : List α} (h : l1.Perm l2) :
    l1.eraseDups.length = l2.eraseDups.length := by
  have h1_nd : l1.eraseDups.Nodup := nodup_eraseDups _
  have h2_nd : l2.eraseDups.Nodup := nodup_eraseDups _
  have h_mem : ∀ x, x ∈ l1.eraseDups ↔ x ∈ l2.eraseDups := fun x => by
    rw [_root_.List.mem_eraseDups, _root_.List.mem_eraseDups]
    exact h.mem_iff
  have h_le : l1.eraseDups.length ≤ l2.eraseDups.length :=
    (_root_.List.Nodup.subperm h1_nd
      (fun _ hx => (h_mem _).mp hx)).length_le
  have h_ge : l2.eraseDups.length ≤ l1.eraseDups.length :=
    (_root_.List.Nodup.subperm h2_nd
      (fun _ hx => (h_mem _).mpr hx)).length_le
  exact Nat.le_antisymm h_le h_ge

/-- Flatten variant of `eraseDups_length_append_le`: the distinct count
    of the flattened list is at most the sum of per-list distinct
    counts. Induction over the outer list. -/
theorem eraseDups_length_flatten_le {α : Type _} [BEq α] [LawfulBEq α]
    (lists : List (List α)) :
    lists.flatten.eraseDups.length
      ≤ (lists.map (·.eraseDups.length)).sum := by
  induction lists with
  | nil => simp
  | cons l rest ih =>
      rw [_root_.List.flatten_cons, _root_.List.map_cons,
          _root_.List.sum_cons]
      exact Nat.le_trans
        (eraseDups_length_append_le l rest.flatten)
        (Nat.add_le_add_left ih _)

/-! ## 6. Sort / countP / floor helpers (cutoff infrastructure) -/

/-- `mergeSort` preserves `countP`: sorting permutes the list and
    `countP` is permutation-invariant. -/
theorem List.mergeSort_countP_eq {α : Type}
    (l : List α) (r : α → α → Bool) (p : α → Bool) :
    (l.mergeSort r).countP p = l.countP p :=
  (l.mergeSort_perm r).countP_eq p

/-- Sorted-desc monotone-prefix: in a `(· ≥ ·)`-sorted list, if the
    `k`-th element is `< v`, every later element is also `< v`. -/
theorem List.sorted_desc_lt_of_get_lt {α : Type} [LinearOrder α]
    {s : List α} (h_sort : s.Pairwise (· ≥ ·))
    {k j : Nat} (h_kj : k ≤ j) (h_jlen : j < s.length)
    {v : α} (h_low : s[k]'(Nat.lt_of_le_of_lt h_kj h_jlen) < v) :
    s[j]'h_jlen < v := by
  rcases Nat.eq_or_lt_of_le h_kj with h_eq | h_lt
  · subst h_eq; exact h_low
  · have h_klen : k < s.length :=
      Nat.lt_of_lt_of_le h_lt (Nat.le_of_lt h_jlen)
    have h_ge : s[k]'h_klen ≥ s[j]'h_jlen :=
      h_sort.rel_get_of_lt
        (a := ⟨k, h_klen⟩) (b := ⟨j, h_jlen⟩) (by simpa using h_lt)
    exact lt_of_le_of_lt h_ge h_low

/-- Sorted-desc indexing: for `s.Pairwise (· ≥ ·)`, if the count of
    elements `≥ v` exceeds `k`, then the `k`-th element itself is
    `≥ v`. Contrapositive of the prefix-monotonicity lemma. -/
theorem List.sorted_desc_get_ge_of_countP {α : Type} [LinearOrder α]
    {s : List α} (h_sort : s.Pairwise (· ≥ ·)) {v : α}
    {k : Nat} (h_lt : k < s.length)
    (h_count : k < s.countP (· ≥ v)) :
    s[k]'h_lt ≥ v := by
  by_contra h_neg
  have h_neg' : s[k]'h_lt < v := lt_of_not_ge h_neg
  -- All indices `j ≥ k` have `s[j] < v`, so only indices `< k` may
  -- contribute to the count → countP ≤ k, contradicting `k < countP`.
  have h_drop : (s.drop k).countP (· ≥ v) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    rw [List.mem_drop_iff_getElem] at hx
    obtain ⟨i, h_lo, h_eq⟩ := hx
    -- `h_lo : i + k < s.length`, `h_eq : s[k + i] = x`.
    have h_jlen : k + i < s.length := by
      rw [Nat.add_comm]; exact h_lo
    have h_kj : k ≤ k + i := Nat.le_add_right k i
    have h_lt_at_j : s[k + i]'h_jlen < v :=
      List.sorted_desc_lt_of_get_lt h_sort h_kj h_jlen h_neg'
    rw [← h_eq]
    change ¬ decide (s[k + i]'h_jlen ≥ v) = true
    rw [decide_eq_true_iff]
    exact not_le.mpr h_lt_at_j
  have h_split : s.countP (· ≥ v)
      = (s.take k).countP (· ≥ v) + (s.drop k).countP (· ≥ v) := by
    rw [← List.countP_append, List.take_append_drop]
  rw [h_split, h_drop, Nat.add_zero] at h_count
  have h_take_len : (s.take k).length ≤ k := by
    simp [List.length_take, Nat.min_le_left]
  have h_take_le : (s.take k).countP (· ≥ v) ≤ k :=
    Nat.le_trans List.countP_le_length h_take_len
  exact absurd (h_count.trans_le h_take_le) (Nat.lt_irrefl k)

/-- Floor-of-sum bound on `Rat`: `⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1`. Direct
    rearrangement of mathlib's `Int.le_floor_add_floor`. -/
theorem Rat.floor_add_le (x y : Rat) :
    (x + y).floor ≤ x.floor + y.floor + 1 := by
  have h := Int.le_floor_add_floor x y
  -- `Rat.floor x = ⌊x⌋`; mathlib uses `⌊·⌋` notation. Identify them.
  change ⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1
  linarith

/-- List variant: for non-empty `xs : List Rat`,
    `⌊Σ xs⌋ ≤ Σ ⌊xs⌋ + (xs.length - 1)`. Induction on `xs`, base
    case length 1 trivial; step uses `Rat.floor_add_le`. -/
theorem List.sum_floor_le :
    ∀ (xs : List Rat), xs ≠ [] →
      xs.sum.floor ≤ (xs.map Rat.floor).sum + (xs.length - 1 : Int)
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: ys, _ => by
    have ih := List.sum_floor_le (y :: ys) (List.cons_ne_nil y ys)
    have h_step : (x + (y :: ys).sum).floor
        ≤ x.floor + (y :: ys).sum.floor + 1 := Rat.floor_add_le _ _
    -- Reduce all `(y :: ys)` cons forms uniformly across goal,
    -- h_step, and ih, so linarith can chain the two inequalities.
    simp only [List.sum_cons, List.map_cons, List.length_cons] at h_step ih ⊢
    -- Goal:
    --   (x + (y + ys.sum)).floor
    --     ≤ x.floor + (y.floor + (ys.map Rat.floor).sum) + (ys.length + 1)
    -- h_step: (x + (y + ys.sum)).floor
    --     ≤ x.floor + (y + ys.sum).floor + 1
    -- ih: (y + ys.sum).floor
    --   ≤ y.floor + (ys.map Rat.floor).sum + ((ys.length + 1 - 1 : Int))
    have h_off : (((ys.length + 1 : Nat) - 1 : Nat) : Int) = ys.length := by
      simp
    push_cast at *
    linarith

/-- Forward sorted-desc lower bound on countP: in a `(· ≥ ·)`-sorted
    `s` of length `> k`, at least `k + 1` elements are `≥ s[k]`. -/
theorem List.sorted_desc_le_countP_get {α : Type} [LinearOrder α] :
    ∀ {s : List α}, s.Pairwise (· ≥ ·) →
      ∀ {k : Nat} (h_lt : k < s.length),
        k + 1 ≤ s.countP (· ≥ s[k]'h_lt)
  | [], _, k, h_lt => absurd h_lt (by simp)
  | x :: xs, h_sort, 0, _ => by
    -- `x = s[0]` satisfies `x ≥ x`, so countP ≥ 1.
    rw [List.countP_cons]
    simp [Nat.zero_lt_succ]
  | x :: xs, h_sort, Nat.succ k', h_lt => by
    have h_xs_lt : k' < xs.length := by
      simp at h_lt; omega
    have h_xs_sort : xs.Pairwise (· ≥ ·) := List.Pairwise.tail h_sort
    have ih := List.sorted_desc_le_countP_get h_xs_sort h_xs_lt
    -- Need: x ≥ xs[k']. Since x is the head and xs[k'] is later in
    -- the sorted-desc list, x ≥ xs[k'].
    have h_x_ge : x ≥ xs[k']'h_xs_lt := by
      rcases h_sort with _ | ⟨h_head, _⟩
      exact h_head _ (List.getElem_mem h_xs_lt)
    -- countP (x :: xs) (· ≥ s[k]) where s[k] = xs[k']:
    -- decompose to (if x ≥ xs[k'] then 1 else 0) + xs.countP.
    rw [List.countP_cons]
    simp only [show (k'.succ : Nat) = k' + 1 from rfl,
               List.getElem_cons_succ]
    have h_dec : decide (x ≥ xs[k']'h_xs_lt) = true := decide_eq_true h_x_ge
    simp only [h_dec, if_true]
    omega

/-- Pointwise lower bound on `countP`: if every element of `l`
    satisfying `q` also satisfies `p`, then `l.countP q ≤ l.countP p`. -/
theorem List.countP_le_countP_of_imp {α : Type} {l : List α}
    {p q : α → Bool} (h : ∀ x, q x = true → p x = true) :
    l.countP q ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases hq : q x with
    | true =>
      have hp := h x hq
      simp [hp]; omega
    | false =>
      cases hp : p x with
      | true => simp; omega
      | false => simp; omega

/-! ## 7. Generic associative-commutative fold helpers

  Two facts about `fold1`-from-head for an assoc+comm op:
  (i) the fold is permutation-invariant; (ii) the per-partition flatten
  of values folds to the same value as folding the per-partition fold
  values (after dropping `none`s). -/

/-- `foldl op` accumulates an `op`-prefix into the seed for assoc+comm
    `op`: `xs.foldl op (op a b) = op a (xs.foldl op b)`. -/
theorem List.foldl_op_pull {α : Type} (op : α → α → α)
    [Std.Associative op] [Std.Commutative op]
    (xs : List α) (a b : α) :
    xs.foldl op (op a b) = op a (xs.foldl op b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    change cs.foldl op (op (op a b) c) = op a (cs.foldl op (op b c))
    have h_assoc : op (op a b) c = op a (op b c) := Std.Associative.assoc a b c
    rw [h_assoc, ih]

/-- `fold1` is permutation-invariant for assoc+comm `op`. -/
theorem List.fold1_perm_eq {α : Type} (op : α → α → α)
    [Std.Associative op] [Std.Commutative op]
    {xs ys : List α} (h : xs.Perm ys) :
    List.fold1 op xs = List.fold1 op ys := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    -- (a :: l₁) ~ (a :: l₂); l₁ ~ l₂ from `cons`.
    -- IH gives `fold1 op l₁ = fold1 op l₂`, but we need
    -- `l₁.foldl op a = l₂.foldl op a` which is `Perm.foldl_op_eq`.
    rename_i l₁ l₂ perm_l
    change (some (l₁.foldl op a) : Option α) = some (l₂.foldl op a)
    exact congrArg some perm_l.foldl_op_eq
  | swap a b l =>
    -- `swap a b l : (b :: a :: l).Perm (a :: b :: l)`.
    -- LHS: fold1 op (b :: a :: l) = some ((a :: l).foldl op b)
    -- RHS: fold1 op (a :: b :: l) = some ((b :: l).foldl op a)
    change (some ((a :: l).foldl op b) : Option α)
      = some ((b :: l).foldl op a)
    rw [_root_.List.foldl_cons, _root_.List.foldl_cons]
    -- Goal: l.foldl op (op b a) = l.foldl op (op a b)
    have h_ab : op b a = op a b := Std.Commutative.comm b a
    rw [h_ab]
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- `fold1 op` of a flatten equals `fold1 op` of the per-list `fold1`
    values (after dropping `none`s). -/
theorem List.fold1_flatten_eq_fold1_filterMap {α : Type} (op : α → α → α)
    [Std.Associative op] [Std.Commutative op]
    (xss : List (List α)) :
    List.fold1 op xss.flatten
      = List.fold1 op ((xss.map (List.fold1 op)).filterMap id) := by
  induction xss with
  | nil => rfl
  | cons ys rest ih =>
    cases h_ys : ys with
    | nil =>
      -- ys = [] ⇒ flatten unchanged, filterMap drops `none`.
      simp only [_root_.List.flatten_cons, _root_.List.nil_append,
                 _root_.List.map_cons, List.fold1, _root_.List.filterMap_cons]
      exact ih
    | cons z zs =>
      -- ys = z :: zs (non-empty); contributes `some (zs.foldl op z)`.
      simp only [_root_.List.flatten_cons, _root_.List.map_cons,
                 List.fold1, _root_.List.filterMap_cons, id_eq]
      -- Goal: fold1 op ((z :: zs) ++ rest.flatten)
      --     = fold1 op (zs.foldl op z :: (rest.map fold1).filterMap id)
      change List.fold1 op ((z :: zs) ++ rest.flatten)
        = List.fold1 op
            (zs.foldl op z :: (rest.map (List.fold1 op)).filterMap id)
      rw [_root_.List.cons_append]
      change (some ((zs ++ rest.flatten).foldl op z) : Option α)
        = some (((rest.map (List.fold1 op)).filterMap id).foldl op
            (zs.foldl op z))
      apply congrArg some
      rw [_root_.List.foldl_append]
      -- Goal: rest.flatten.foldl op (zs.foldl op z)
      --     = ((rest.map fold1).filterMap id).foldl op (zs.foldl op z)
      cases h_rf : rest.flatten with
      | nil =>
        -- rest.flatten = [] ⇒ each ys' ∈ rest is [] ⇒ filterMap drops all
        have h_fm_nil :
            (rest.map (List.fold1 op)).filterMap id = [] := by
          apply _root_.List.filterMap_eq_nil_iff.mpr
          intro o ho
          rcases _root_.List.mem_map.mp ho with ⟨ys', hys'_in_rest, hys'_eq⟩
          have h_ys'_nil : ys' = [] := by
            apply _root_.List.eq_nil_iff_forall_not_mem.mpr
            intro x hx
            have hx_in_flat : x ∈ rest.flatten :=
              _root_.List.mem_flatten.mpr ⟨ys', hys'_in_rest, hx⟩
            rw [h_rf] at hx_in_flat
            exact _root_.List.not_mem_nil hx_in_flat
          rw [h_ys'_nil] at hys'_eq
          change (List.fold1 op []) = o at hys'_eq
          rw [← hys'_eq]; rfl
        rw [h_fm_nil]
      | cons w ws =>
        -- rest.flatten = w :: ws ⇒ filterMap is some non-empty list with same fold.
        rw [h_rf] at ih
        change (some (ws.foldl op w) : Option α)
          = List.fold1 op ((rest.map (List.fold1 op)).filterMap id) at ih
        match h_fm : (rest.map (List.fold1 op)).filterMap id with
        | [] =>
          rw [h_fm] at ih
          simp [List.fold1] at ih
        | u :: us =>
          rw [h_fm] at ih
          change (some (ws.foldl op w) : Option α) = some (us.foldl op u) at ih
          have h_eq : ws.foldl op w = us.foldl op u := Option.some.inj ih
          change (w :: ws).foldl op (zs.foldl op z)
            = (u :: us).foldl op (zs.foldl op z)
          rw [_root_.List.foldl_cons, _root_.List.foldl_cons]
          rw [List.foldl_op_pull op ws (zs.foldl op z) w,
              List.foldl_op_pull op us (zs.foldl op z) u]
          rw [h_eq]

/-! ## 8. Idempotent fold absorption

  Extension of §7: the absorption fact `op a p = a` whenever `a` is the
  fold over the whole list and `p` is the fold over a sub-multiset,
  exploiting `op`'s associativity, commutativity, and idempotence
  (`op x x = x`). -/

/-- `fold1` of a list of two non-empty parts factors through the binary
    op of the per-part fold values. Pure assoc+comm, no idempotence. -/
theorem List.fold1_append_cons {α : Type} (op : α → α → α)
    [Std.Associative op] [Std.Commutative op]
    (x : α) (xs : List α) (y : α) (ys : List α) :
    List.fold1 op ((x :: xs) ++ (y :: ys))
      = some (op (xs.foldl op x) (ys.foldl op y)) := by
  show (some ((xs ++ y :: ys).foldl op x) : Option α)
        = some (op (xs.foldl op x) (ys.foldl op y))
  apply congrArg some
  rw [_root_.List.foldl_append]
  -- Goal: (y :: ys).foldl op (xs.foldl op x)
  --     = op (xs.foldl op x) (ys.foldl op y)
  rw [_root_.List.foldl_cons]
  -- Goal: ys.foldl op (op (xs.foldl op x) y) = op (xs.foldl op x) (ys.foldl op y)
  exact List.foldl_op_pull op ys (xs.foldl op x) y

/-- Idempotent absorption: if `xs` permutes to `sub ++ rest` (with `sub`
    non-empty), then any fold value of `sub` is absorbed into the fold
    of `xs` under an associative+commutative+idempotent `op`. -/
theorem List.fold1_partial_absorb {α : Type} (op : α → α → α)
    [Std.Associative op] [Std.Commutative op] [Std.IdempotentOp op]
    {xs sub rest : List α} {a p : α}
    (h_perm : xs.Perm (sub ++ rest))
    (h_xs_eq : List.fold1 op xs = some a)
    (h_sub_eq : List.fold1 op sub = some p) :
    op a p = a := by
  -- Transfer `fold1 op xs = some a` along the permutation.
  rw [List.fold1_perm_eq op h_perm] at h_xs_eq
  match h_sub : sub, h_sub_eq with
  | [], h_sub_eq' => simp [List.fold1] at h_sub_eq'
  | s :: ss, h_sub_eq' =>
    -- h_sub_eq' : fold1 op (s :: ss) = some p,
    -- so p = ss.foldl op s.
    have h_p : p = ss.foldl op s := by
      change (some (ss.foldl op s) : Option α) = some p at h_sub_eq'
      exact (Option.some.inj h_sub_eq').symm
    match h_rest : rest with
    | [] =>
      -- rest = [] → sub ++ rest = sub, so a = p.
      rw [_root_.List.append_nil] at h_xs_eq
      change (some (ss.foldl op s) : Option α) = some a at h_xs_eq
      have h_a : a = p := by
        rw [h_p]; exact (Option.some.inj h_xs_eq).symm
      rw [h_a]
      exact Std.IdempotentOp.idempotent p
    | r :: rs =>
      -- rest = r :: rs (non-empty); use append_cons to factor.
      rw [List.fold1_append_cons op s ss r rs] at h_xs_eq
      have h_a : a = op (ss.foldl op s) (rs.foldl op r) :=
        (Option.some.inj h_xs_eq).symm
      have h_a_p : a = op p (rs.foldl op r) := by rw [h_a, h_p]
      -- op a p = op (op p q) p = op p (op q p) = op p (op p q) = op (op p p) q
      -- = op p q = a.  (q := rs.foldl op r)
      rw [h_a_p]
      have h_pp : op p p = p := Std.IdempotentOp.idempotent p
      have h_step : op (op p (rs.foldl op r)) p
          = op (op p p) (rs.foldl op r) := by
        have h1 : op (op p (rs.foldl op r)) p
                = op p (op (rs.foldl op r) p) :=
          Std.Associative.assoc (op := op) p (rs.foldl op r) p
        have h2 : op (rs.foldl op r) p = op p (rs.foldl op r) :=
          Std.Commutative.comm (op := op) (rs.foldl op r) p
        have h3 : op p (op p (rs.foldl op r))
                = op (op p p) (rs.foldl op r) :=
          (Std.Associative.assoc (op := op) p p (rs.foldl op r)).symm
        rw [h1, h2, h3]
      rw [h_step, h_pp]

end LeanDBProof
