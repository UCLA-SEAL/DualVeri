import LeanDBProof.Basic
open LeanDBProof

namespace ScopeCheck

abbrev SInt : Schema := [⟨"v", Int⟩]
abbrev SReal : Schema := [⟨"v", Real⟩]
abbrev SBool : Schema := [⟨"b", Bool⟩]

-- ===== batch 1: aggregators that map to a direct Expr primitive =====

def aggCountDistinct : Expr (Database SInt) (Row [⟨"r", Nat⟩]) :=
  Expr.consRow "r" (Expr.countDistinct "v") Expr.nilRow

def aggCount : Expr (Database SInt) (Row [⟨"r", Nat⟩]) :=
  Expr.consRow "r" (Expr.count "v") Expr.nilRow

def aggMax : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.max "v") Expr.nilRow

def aggMin : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.min "v") Expr.nilRow

def aggProduct : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.product "v") Expr.nilRow

def aggArrayAgg : Expr (Database SInt) (Row [⟨"r", List Int⟩]) :=
  Expr.consRow "r" (Expr.collectList "v") Expr.nilRow

noncomputable def aggAvg : Expr (Database SReal) (Row [⟨"r", Real⟩]) :=
  Expr.consRow "r" (Expr.avg "v") Expr.nilRow

noncomputable def aggMedian : Expr (Database SReal) (Row [⟨"r", Real⟩]) :=
  Expr.consRow "r" (Expr.median "v") Expr.nilRow

def aggCountIfBool : Expr (Database SBool) (Row [⟨"r", Nat⟩]) :=
  Expr.consRow "r" (Expr.countIf "b") Expr.nilRow

def aggRegrCount : Expr (Database SInt) (Row [⟨"r", Nat⟩]) :=
  Expr.consRow "r"
    (Expr.pairwiseAgg "v" "v" (fun (_ _ : Int) => (1 : Nat))) Expr.nilRow

-- percentile_approx at p=0 is exactly min, at p=1 is exactly max
def aggPercentileP0 : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.min "v") Expr.nilRow

def aggPercentileP1 : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.max "v") Expr.nilRow

-- ===== batch 2: moment sufficient-stats + predicate count + sum =====

-- Single-column moment row. Under self (val,val) the pairwise sufficient
-- stats collapse to these single-column moments, so this one aggregator
-- carries every variance/stddev/covar/corr/regr/skewness/kurtosis statistic
-- (each is a closed-form function of n, Σx, Σx², Σx³, Σx⁴ — computed in the
-- relation).
noncomputable def aggMoments : Expr (Database SReal)
    (Row [⟨"n", Nat⟩, ⟨"s1", Real⟩, ⟨"s2", Real⟩, ⟨"s3", Real⟩,
          ⟨"s4", Real⟩]) :=
  Expr.consRow "n" (Expr.count "v")
    (Expr.consRow "s1" (Expr.pairwiseAgg "v" "v" (fun (x _ : Real) => x))
      (Expr.consRow "s2" (Expr.pairwiseAgg "v" "v" (fun (x _ : Real) => x * x))
        (Expr.consRow "s3"
            (Expr.pairwiseAgg "v" "v" (fun (x _ : Real) => x * x * x))
          (Expr.consRow "s4"
              (Expr.pairwiseAgg "v" "v" (fun (x _ : Real) => x * x * x * x))
            Expr.nilRow))))

-- count_if with a predicate (e.g. val > 0): collect the non-null values,
-- filter by the predicate, take the length.
def aggCountIfPred : Expr (Database SInt) (Row [⟨"r", Nat⟩]) :=
  Expr.consRow "r"
    (Expr.compose
      (Expr.filter (Expr.collectList "v") (Expr.gt Expr.id (Expr.lit (0 : Int))))
      Expr.size)
    Expr.nilRow

-- try_sum / try_sum_nonnull_nonneg reduce to plain sum (overflow never
-- triggers in the unbounded-Int model; the non-null/non-negative
-- precondition is on the input, not the operation).
def aggSum : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.sum "v") Expr.nilRow

-- try_sum over the non-negative projection: Σ max(x, 0) over non-null rows.
def aggTrySumNonneg : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r"
    (Expr.pairwiseAgg "v" "v" (fun (x _ : Int) => if x ≥ 0 then x else 0))
    Expr.nilRow

-- first/last non-null in list order (collect then index). Expressible in
-- the model's ordered-list semantics, but Spark first/last are
-- order-nondeterministic after shuffle.
def aggFirstNonNull : Expr (Database SInt) (Row [⟨"r", Option Int⟩]) :=
  Expr.consRow "r"
    (Expr.compose (Expr.collectList "v") (Expr.elementAt Expr.id (Expr.lit 1)))
    Expr.nilRow

def aggLastNonNull : Expr (Database SInt) (Row [⟨"r", Option Int⟩]) :=
  Expr.consRow "r"
    (Expr.compose (Expr.collectList "v")
      (Expr.elementAt Expr.id (Expr.lit (-1))))
    Expr.nilRow

-- ===== batch 4: newly-added primitives (sumDistinct, mode) =====

-- sum_distinct (and sum_distinct_nonneg — same op, non-negativity is an
-- input precondition).
def aggSumDistinct : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.sumDistinct "v") Expr.nilRow

-- mode (deterministic=True → lowest value on ties), int column.
def aggModeInt : Expr (Database SInt) (Row [⟨"r", Int⟩]) :=
  Expr.consRow "r" (Expr.mode "v") Expr.nilRow

-- mode on a bool column (round_050).
def aggModeBool : Expr (Database SBool) (Row [⟨"r", Bool⟩]) :=
  Expr.consRow "r" (Expr.mode "b") Expr.nilRow

-- ===== recombine: per-group result rows -> combined value =====

abbrev K : Schema := [⟨"k", Int⟩]          -- key schema
abbrev R1 : Schema := [⟨"r", Int⟩]         -- single scalar result cell
abbrev RL : Schema := [⟨"r", List Int⟩]    -- list (bag) result cell

-- Extract the "r" cells of the per-group rows, dropping null cells
-- (= array_compact of the per-partition results).
noncomputable def cells (db : Database (K ⊕ R1)) : List Int :=
  (db.map (fun row =>
    runExpr (Expr.byName "r" : Expr (Row (K ⊕ R1)) Int) row)).filterMap id

-- array_max / array_min : null-skip fold to the extremum (none if empty).
noncomputable def recArrayMax (db : Database (K ⊕ R1)) : Option Int :=
  match cells db with | [] => none | x :: xs => some (xs.foldl (· ⊔ ·) x)

noncomputable def recArrayMin (db : Database (K ⊕ R1)) : Option Int :=
  match cells db with | [] => none | x :: xs => some (xs.foldl (· ⊓ ·) x)

-- min_max_bounds : the (min, max) pair over the non-null results.
noncomputable def recBounds (db : Database (K ⊕ R1)) : Option (Int × Int) :=
  match cells db with
  | []      => none
  | x :: xs => some (xs.foldl (· ⊓ ·) x, xs.foldl (· ⊔ ·) x)

-- compact_list : the list of non-null per-group results.
noncomputable def recCompactList (db : Database (K ⊕ R1)) : List Int := cells db

-- compact_distinct_list : non-null results with duplicates removed.
noncomputable def recCompactDistinct (db : Database (K ⊕ R1)) : List Int :=
  (cells db).dedup

-- defined_count_and_total : (#non-null results, #groups).
noncomputable def recCountTotal (db : Database (K ⊕ R1)) : Nat × Nat :=
  ((cells db).length, db.length)

-- compact_list_and_null_flag : (non-null results, was any group result null?).
noncomputable def recListNullFlag (db : Database (K ⊕ R1)) : List Int × Bool :=
  (cells db, (cells db).length ≠ db.length)

-- flatten : per-group results are bags; concatenate them into one bag.
noncomputable def recFlatten (db : Database (K ⊕ RL)) : List Int :=
  ((db.map (fun row =>
      runExpr (Expr.byName "r" : Expr (Row (K ⊕ RL)) (List Int)) row)).filterMap
    id).flatten

-- ===== relation: Option (Row AggSchema) -> recombine output -> Prop =====

abbrev AggS : Schema := [⟨"r", Int⟩]

-- the aggregator's scalar value (none = empty/all-null global)
noncomputable def aggVal (a : Option (Row AggS)) : Option Int :=
  a.bind (fun row => runExpr (Expr.byName "r" : Expr (Row AggS) Int) row)

-- 1. geq : global ≥ recombined (null either side = vacuous pass)
noncomputable def relGeq (a : Option (Row AggS)) (r : Option Int) : Prop :=
  match aggVal a, r with | some av, some rv => av ≥ rv | _, _ => True

-- 2. eq : exact equality (both-null counts equal)
noncomputable def relEq (a : Option (Row AggS)) (r : Option Int) : Prop :=
  aggVal a = r

-- 3. bounded : lo ≤ global ≤ hi
noncomputable def relBounded (a : Option (Row AggS)) (r : Option (Int × Int)) :
    Prop :=
  match aggVal a, r with
  | some av, some (lo, hi) => lo ≤ av ∧ av ≤ hi
  | _, _ => True

-- 4. null_iff_empty : global null ⟺ no defined per-group result
noncomputable def relNullIffEmpty (a : Option (Row AggS)) (r : List Int) : Prop :=
  (aggVal a = none) ↔ (r = [])

-- 5. zero_iff_max_zero : global = 0 ⟺ recombined max is 0 or none
noncomputable def relZeroIffMaxZero (a : Option (Row AggS)) (r : Option Int) :
    Prop :=
  (aggVal a = some 0) ↔ (r = some 0 ∨ r = none)

-- 6. nonempty_implies_defined
noncomputable def relNonemptyDefined (a : Option (Row AggS)) (r : List Int) :
    Prop :=
  r ≠ [] → aggVal a ≠ none

-- 7. nonempty_implies_defined_nonneg
noncomputable def relNonemptyDefinedNonneg (a : Option (Row AggS)) (r : List Int) :
    Prop :=
  r ≠ [] → (aggVal a ≠ none ∧ ∀ v, aggVal a = some v → v ≥ 0)

-- 8. nonempty_implies_defined_geq_neg2 (kurtosis lower bound)
noncomputable def relNonemptyDefinedGeqNeg2 (a : Option (Row AggS))
    (r : List Int) : Prop :=
  r ≠ [] → (aggVal a ≠ none ∧ ∀ v, aggVal a = some v → v ≥ -2)

-- 9. membership_ignore_nulls
noncomputable def relMembership (a : Option (Row AggS)) (r : List Int) : Prop :=
  (aggVal a = none ∧ r = []) ∨ (∃ v, aggVal a = some v ∧ v ∈ r)

-- 10. nonnull_member
noncomputable def relNonnullMember (a : Option (Row AggS)) (r : List Int) : Prop :=
  ∀ v, aggVal a = some v → v ∈ r

-- 11. nullsafe_member (recombine = (list, null-flag))
noncomputable def relNullsafeMember (a : Option (Row AggS))
    (r : List Int × Bool) : Prop :=
  (∀ v, aggVal a = some v → v ∈ r.1) ∧ (aggVal a = none → r.2 = true)

-- 12. defined_max_implies_eq
noncomputable def relDefinedMaxEq (a : Option (Row AggS)) (r : Option Int) :
    Prop :=
  ∀ rv, r = some rv → aggVal a = some rv

-- 13. defined_min_implies_eq
noncomputable def relDefinedMinEq (a : Option (Row AggS)) (r : Option Int) :
    Prop :=
  ∀ rv, r = some rv → aggVal a = some rv

-- 14. all_defined_equal
noncomputable def relAllDefinedEqual (a : Option (Row AggS)) (r : List Int) :
    Prop :=
  r ≠ [] → (∃ v, aggVal a = some v ∧ ∀ x ∈ r, x = v)

-- 15. uniform_implies_eq
noncomputable def relUniformEq (a : Option (Row AggS)) (r : List Int) : Prop :=
  (r = [] → aggVal a = none) ∧
  (∀ v, r ≠ [] → (∀ x ∈ r, x = v) → aggVal a = some v)

-- 16. all_positive_implies_positive (recombine = (min, max) bounds)
noncomputable def relAllPosPos (a : Option (Row AggS)) (r : Option (Int × Int)) :
    Prop :=
  ∀ lo hi, r = some (lo, hi) → lo > 0 → (∃ v, aggVal a = some v ∧ v > 0)

-- 17. all_one_implies_one
noncomputable def relAllOneOne (a : Option (Row AggS)) (r : Option (Int × Int)) :
    Prop :=
  ∀ lo hi, r = some (lo, hi) → (lo = 1 ∧ hi = 1) → aggVal a = some 1

-- 18. global_defined_implies_all_defined (recombine = (count, total))
noncomputable def relGlobalDefImpliesAll (a : Option (Row AggS)) (r : Nat × Nat) :
    Prop :=
  aggVal a ≠ none → r.1 = r.2

-- ===== relation: statistic reconstruction from the moment row =====

abbrev MomS : Schema :=
  [⟨"n", Nat⟩, ⟨"s1", Real⟩, ⟨"s2", Real⟩, ⟨"s3", Real⟩, ⟨"s4", Real⟩]

-- population variance from the moment row: Σx²/n − (Σx/n)²
noncomputable def varPopOf (a : Option (Row MomS)) : Option Real :=
  match a with
  | none => none
  | some row =>
    let n  := runExpr (Expr.byName "n"  : Expr (Row MomS) Nat) row
    let s1 := runExpr (Expr.byName "s1" : Expr (Row MomS) Real) row
    let s2 := runExpr (Expr.byName "s2" : Expr (Row MomS) Real) row
    match n, s1, s2 with
    | some nn, some a1, some a2 =>
        if nn = 0 then none
        else some (a2 / (nn : Real) - (a1 / (nn : Real)) ^ 2)
    | _, _, _ => none

-- var_pop geq (round 004): global var_pop ≥ recombined min of per-group var_pop
noncomputable def relVarPopGeq (a : Option (Row MomS)) (r : Option Real) : Prop :=
  match varPopOf a, r with | some av, some rv => av ≥ rv | _, _ => True

-- stddev_pop = sqrt(var_pop): uses Real.sqrt (round 005 / 036)
noncomputable def stddevPopOf (a : Option (Row MomS)) : Option Real :=
  (varPopOf a).map Real.sqrt

noncomputable def relStddevGeq (a : Option (Row MomS)) (r : Option Real) : Prop :=
  match stddevPopOf a, r with | some av, some rv => av ≥ rv | _, _ => True

-- self-correlation corr(x,x) = 1 when defined (≥2 distinct), else none
-- (defined via the moment row having positive variance). corr_eq form.
noncomputable def corrSelfOf (a : Option (Row MomS)) : Option Real :=
  match varPopOf a with
  | some v => if v > 0 then some 1 else none
  | none   => none

noncomputable def relCorrDefinedMaxEq (a : Option (Row MomS)) (r : Option Real) :
    Prop :=
  ∀ rv, r = some rv → corrSelfOf a = some rv

-- ===== relation: array_agg pipelines (bag vs flattened bag) =====

abbrev BagS : Schema := [⟨"r", List Int⟩]

-- the global aggregated bag (none/empty -> [])
noncomputable def aggBag (a : Option (Row BagS)) : List Int :=
  (a.bind (fun row =>
    runExpr (Expr.byName "r" : Expr (Row BagS) (List Int)) row)).getD []

-- multiset equality (sort_eq, compact_sort_eq): same values+multiplicity
noncomputable def relMultisetEq (a : Option (Row BagS)) (r : List Int) : Prop :=
  (aggBag a).Perm r

-- set equality (distinct_sort_eq, compact_distinct_sort_eq)
noncomputable def relSetEq (a : Option (Row BagS)) (r : List Int) : Prop :=
  (aggBag a).dedup.Perm r.dedup

-- max equal (max_eq, sort_max_eq, distinct_max_eq, compact_max_eq,
-- shuffle_max_eq, compact_distinct_max_eq, distinct_sort_max_eq,
-- sort_compact_max_eq)
noncomputable def relMaxEq (a : Option (Row BagS)) (r : List Int) : Prop :=
  (aggBag a).max? = r.max?

-- min equal (min_eq + its sort/shuffle/distinct/compact variants)
noncomputable def relMinEq (a : Option (Row BagS)) (r : List Int) : Prop :=
  (aggBag a).min? = r.min?

-- size equal (size_eq + compact/sort/shuffle variants)
noncomputable def relSizeEq (a : Option (Row BagS)) (r : List Int) : Prop :=
  (aggBag a).length = r.length

-- distinct-size equal (distinct_size_eq + shuffle/sort/compact variants)
noncomputable def relDistinctSizeEq (a : Option (Row BagS)) (r : List Int) :
    Prop :=
  (aggBag a).dedup.length = r.dedup.length

-- ===== end-to-end assembly check: full var_pop / array_min / geq triplet =====

-- per-group var_pop computed from that group's moment cells (read off the
-- KeySchema ⊕ MomS row), then array_min over the defined ones.
noncomputable def varPopOfRow (row : Row (K ⊕ MomS)) : Option Real :=
  let n  := runExpr (Expr.byName "n"  : Expr (Row (K ⊕ MomS)) Nat) row
  let s1 := runExpr (Expr.byName "s1" : Expr (Row (K ⊕ MomS)) Real) row
  let s2 := runExpr (Expr.byName "s2" : Expr (Row (K ⊕ MomS)) Real) row
  match n, s1, s2 with
  | some nn, some a1, some a2 =>
      if nn = 0 then none
      else some (a2 / (nn : Real) - (a1 / (nn : Real)) ^ 2)
  | _, _, _ => none

noncomputable def varPopRecombineMin (db : Database (K ⊕ MomS)) : Option Real :=
  match (db.map varPopOfRow).filterMap id with
  | []      => none
  | x :: xs => some (xs.foldl (· ⊓ ·) x)

-- The full triplet, with schemas forced to line up:
--   aggregator : Expr (Database SReal) (Row MomS)      [= aggMoments]
--   recombine  : Database (K ⊕ MomS) -> Option Real    [varPopRecombineMin]
--   relation   : Option (Row MomS) -> Option Real -> Prop  [relVarPopGeq]
-- This `def` only typechecks if the three components compose: relation's
-- aggregator-slot = Option of aggregator output, relation's recombine-slot
-- = recombine output type.
noncomputable def varPopTripletComposes
    (aggregator : Expr (Database SReal) (Row MomS))
    (recombine  : Database (K ⊕ MomS) → Option Real)
    (relation   : Option (Row MomS) → Option Real → Prop)
    (db : Database SReal) (grouped : Database (K ⊕ MomS)) : Prop :=
  relation (runExpr aggregator db) (recombine grouped)

noncomputable def varPopFullTriplet
    (db : Database SReal) (grouped : Database (K ⊕ MomS)) : Prop :=
  varPopTripletComposes aggMoments varPopRecombineMin relVarPopGeq db grouped

-- Same end-to-end shape for array_agg / flatten / max_eq (already-typed pieces).
noncomputable def arrayAggMaxTripletComposes
    (aggregator : Expr (Database SInt) (Row BagS))
    (recombine  : Database (K ⊕ RL) → List Int)
    (relation   : Option (Row BagS) → List Int → Prop)
    (db : Database SInt) (grouped : Database (K ⊕ RL)) : Prop :=
  relation (runExpr aggregator db) (recombine grouped)

noncomputable def arrayAggMaxFullTriplet
    (db : Database SInt) (grouped : Database (K ⊕ RL)) : Prop :=
  arrayAggMaxTripletComposes aggArrayAgg recFlatten relMaxEq db grouped

-- ===== every moment-based statistic, reconstructed explicitly =====

-- read (n, Σx, Σx², Σx³, Σx⁴) off the moment row (n cast to Real)
noncomputable def momentsOf (a : Option (Row MomS)) :
    Option (Real × Real × Real × Real × Real) :=
  match a with
  | none => none
  | some row =>
    match runExpr (Expr.byName "n"  : Expr (Row MomS) Nat) row,
          runExpr (Expr.byName "s1" : Expr (Row MomS) Real) row,
          runExpr (Expr.byName "s2" : Expr (Row MomS) Real) row,
          runExpr (Expr.byName "s3" : Expr (Row MomS) Real) row,
          runExpr (Expr.byName "s4" : Expr (Row MomS) Real) row with
    | some nn, some a1, some a2, some a3, some a4 =>
        some ((nn : Real), a1, a2, a3, a4)
    | _, _, _, _, _ => none

-- mean  (regr_avgx, regr_avgy)  = Σx / n
noncomputable def meanOf (a : Option (Row MomS)) : Option Real :=
  match momentsOf a with
  | some (n, s1, _, _, _) => if n = 0 then none else some (s1 / n)
  | none => none

-- sample variance  (var_samp, covar_samp self)  = (Σx² − (Σx)²/n)/(n−1)
noncomputable def varSampOf (a : Option (Row MomS)) : Option Real :=
  match momentsOf a with
  | some (n, s1, s2, _, _) =>
      if n ≤ 1 then none else some ((s2 - s1 ^ 2 / n) / (n - 1))
  | none => none

-- sample stddev  (stddev_samp)  = sqrt(var_samp)
noncomputable def stddevSampOf (a : Option (Row MomS)) : Option Real :=
  (varSampOf a).map Real.sqrt

-- corrected sum of squares  (regr_sxx, regr_syy, regr_sxy self)  = Σ(x−x̄)²
noncomputable def sxxOf (a : Option (Row MomS)) : Option Real :=
  match momentsOf a with
  | some (n, s1, s2, _, _) => if n = 0 then none else some (s2 - s1 ^ 2 / n)
  | none => none

-- skewness  = m3 / σ³,  m3 = Σ(x−x̄)³/n,  σ = sqrt(var_pop); none if var ≤ 0
noncomputable def skewnessOf (a : Option (Row MomS)) : Option Real :=
  match momentsOf a with
  | some (n, s1, s2, s3, _) =>
      if n = 0 then none else
        let xbar := s1 / n
        let m2 := s2 / n - xbar ^ 2
        let m3 := s3 / n - 3 * xbar * (s2 / n) + 2 * xbar ^ 3
        if m2 ≤ 0 then none else some (m3 / (Real.sqrt m2) ^ 3)
  | none => none

-- excess kurtosis  = m4 / σ⁴ − 3,  m4 = Σ(x−x̄)⁴/n; none if var ≤ 0
noncomputable def kurtosisOf (a : Option (Row MomS)) : Option Real :=
  match momentsOf a with
  | some (n, s1, s2, s3, s4) =>
      if n = 0 then none else
        let xbar := s1 / n
        let m2 := s2 / n - xbar ^ 2
        let m4 := s4 / n - 4 * xbar * (s3 / n) + 6 * xbar ^ 2 * (s2 / n)
                  - 3 * xbar ^ 4
        if m2 ≤ 0 then none else some (m4 / m2 ^ 2 - 3)
  | none => none

-- self-regression constants (defined when var_pop > 0)
noncomputable def regrSlopeSelfOf (a : Option (Row MomS)) : Option Real :=
  (varPopOf a).bind (fun v => if v > 0 then some 1 else none)
noncomputable def regrR2SelfOf (a : Option (Row MomS)) : Option Real :=
  (varPopOf a).bind (fun v => if v > 0 then some 1 else none)
noncomputable def regrInterceptSelfOf (a : Option (Row MomS)) : Option Real :=
  (varPopOf a).bind (fun v => if v > 0 then some 0 else none)

-- representative relations plugging the new statistics in:
-- skewness null_iff (round 061), kurtosis ≥ −2 (round 064),
-- var_samp nonneg (round 030/056), regr_slope defined-max-eq (round 022/063)
noncomputable def relSkewnessNullIff (a : Option (Row MomS)) (r : List Int) :
    Prop :=
  (skewnessOf a = none) ↔ (r = [])
noncomputable def relKurtosisGeqNeg2 (a : Option (Row MomS)) (r : List Int) :
    Prop :=
  r ≠ [] → (∀ v, kurtosisOf a = some v → v ≥ -2)
noncomputable def relVarSampNonneg (a : Option (Row MomS)) (r : List Int) : Prop :=
  r ≠ [] → (∀ v, varSampOf a = some v → v ≥ 0)
noncomputable def relRegrSlopeDefMaxEq (a : Option (Row MomS)) (r : Option Real) :
    Prop :=
  ∀ rv, r = some rv → regrSlopeSelfOf a = some rv

end ScopeCheck
