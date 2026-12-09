import LeanDBProof.Basic
open LeanDBProof

namespace HOEScopeCheck

-- carrier schema: single integer-array column; elements are nullable
-- (`List (Option Int)`), column-level null is the runExpr outer Option.
abbrev Sarr : Schema := [⟨"arr", List (Option Int)⟩]

/-! Semantic assumptions for element-level lambdas over `Option Int`.

  Spark's SQL-null comparison semantics (`null ⋈ v` → null) is recovered
  by guarding every element comparison with `isNotNull` (Kleene
  `false & null = false` matches strict `&&` on the guard) or pairing it
  with `isNull` in an `or`. The bare `Ord (Option Int)` order places
  `none` below every `some`, and `BEq` is structural — both verified
  here so the guarded renderings below mean what they claim. -/
example : compare (none : Option Int) (some 0) = .lt := by rfl
example : ((none : Option Int) == some 0) = false := by rfl

-- element predicates shared by the guarded renderings
noncomputable def isNegP : Expr (Option Int) Bool :=
  Expr.and Expr.isNotNull (Expr.lt Expr.id (Expr.lit (some 0)))
noncomputable def isPosP : Expr (Option Int) Bool :=
  Expr.and Expr.isNotNull (Expr.gt Expr.id (Expr.lit (some 0)))
noncomputable def nonNegP : Expr (Option Int) Bool :=
  Expr.and Expr.isNotNull (Expr.ge Expr.id (Expr.lit (some 0)))
noncomputable def nullOrNonNegP : Expr (Option Int) Bool :=
  Expr.or Expr.isNull (Expr.ge Expr.id (Expr.lit (some 0)))

-- ===== in-scope rounds: lNNN = LHS, rNNN = RHS, same Expr type =====

-- round_001 SizeReverse: size(reverse(arr)) = size(arr)
noncomputable def l001 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr") (Expr.compose Expr.reverse Expr.size)
noncomputable def r001 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr") Expr.size

-- round_007 ArrayContainsZeroVsArrayPosition:
-- coalesce(array_contains(arr,0), false) = coalesce(array_position(arr,0) > 0, false).
-- Lean arrayPosition is 0-based `idxOf?` with `none` = not-found, so the
-- Spark found-test `pos > 0` is rendered as `pos ≠ none`.
noncomputable def l007 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.arrayContains (Expr.byName "arr") (Expr.lit (some 0)))
    (Expr.lit false)
noncomputable def r007 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.ne (Expr.arrayPosition (Expr.byName "arr") (Expr.lit (some 0)))
      (Expr.lit (none : Option Nat)))
    (Expr.lit false)

-- round_009 ArrayExceptSelfIsEmptySize: size(array_except(arr,arr)) = 0
noncomputable def l009 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.arrayExcept (Expr.byName "arr") (Expr.byName "arr"))
    Expr.size
noncomputable def r009 : Expr (Row Sarr) Nat :=
  Expr.lit 0

-- round_012 SizeFilterReverseNegative (guarded comparison: Spark's
-- filter drops null-predicate elements, the isNotNull guard does the same)
noncomputable def l012 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.filter (Expr.compose (Expr.byName "arr") Expr.reverse) isNegP)
    Expr.size
noncomputable def r012 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.filter (Expr.byName "arr") isNegP) Expr.size

-- round_013 ArrayContainsZeroDistinctInvariant
noncomputable def l013 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.arrayContains
      (Expr.compose (Expr.byName "arr") Expr.arrayDistinct)
      (Expr.lit (some 0)))
    (Expr.lit false)
noncomputable def r013 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.arrayContains (Expr.byName "arr") (Expr.lit (some 0)))
    (Expr.lit false)

-- round_015 SizeArrayDistinctReverseInvariant
noncomputable def l015 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr")
    (Expr.compose Expr.reverse (Expr.compose Expr.arrayDistinct Expr.size))
noncomputable def r015 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr")
    (Expr.compose Expr.arrayDistinct Expr.size)

-- round_018 ForallNonNegativeReverseInvariant (bare `>= 0`: a null
-- element makes Spark's forall null and Lean's forall false; the
-- coalesce(·, false) wrapper present on both sides collapses the two)
noncomputable def l018 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.forall (Expr.compose (Expr.byName "arr") Expr.reverse)
      (Expr.ge Expr.id (Expr.lit (some 0))))
    (Expr.lit false)
noncomputable def r018 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.forall (Expr.byName "arr") (Expr.ge Expr.id (Expr.lit (some 0))))
    (Expr.lit false)

-- round_019 ExistsNegativeReverseInvariant (guard explicit in source)
noncomputable def l019 : Expr (Row Sarr) Bool :=
  Expr.exists (Expr.byName "arr") isNegP
noncomputable def r019 : Expr (Row Sarr) Bool :=
  Expr.exists (Expr.compose (Expr.byName "arr") Expr.reverse) isNegP

-- round_021 SizeFlattenSingletonRepeatTransform. The transform callback
-- re-wraps the element (`Expr.id` under `arrayRepeat`), so the singleton
-- lives at type `List (Option (Option Int))`; the callback never returns
-- null, so `arrayCompact` losslessly strips the callback-level Option
-- before `flatten` (whose input must be `List (List _)`).
noncomputable def l021 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.arrayCompact
      (Expr.transform (Expr.byName "arr")
        (Expr.arrayRepeat Expr.id (Expr.lit 1))))
    (Expr.compose Expr.flatten Expr.size)
noncomputable def r021 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr") Expr.size

-- round_022 SizeSignPartitionVsNonNullFilter (guarded comparisons)
noncomputable def l022 : Expr (Row Sarr) Nat :=
  Expr.add
    (Expr.compose (Expr.filter (Expr.byName "arr") isNegP) Expr.size)
    (Expr.compose (Expr.filter (Expr.byName "arr") nonNegP) Expr.size)
noncomputable def r022 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.filter (Expr.byName "arr") Expr.isNotNull) Expr.size

-- round_023 CountNullFilterVsSizeMinusNonNullFilter
noncomputable def l023 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.filter (Expr.byName "arr") Expr.isNull) Expr.size
noncomputable def r023 : Expr (Row Sarr) Nat :=
  Expr.sub (Expr.compose (Expr.byName "arr") Expr.size)
    (Expr.compose (Expr.filter (Expr.byName "arr") Expr.isNotNull) Expr.size)

-- round_024 ForallNonNegativeDistinctInvariant (isNull-guarded or:
-- `true | null = true` in Spark matches `true || false` here)
noncomputable def l024 : Expr (Row Sarr) Bool :=
  Expr.coalesce (Expr.forall (Expr.byName "arr") nullOrNonNegP)
    (Expr.lit true)
noncomputable def r024 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.forall (Expr.compose (Expr.byName "arr") Expr.arrayDistinct)
      nullOrNonNegP)
    (Expr.lit true)

-- round_025 SizeDistinctNegativeFilterCommute (guarded comparison)
noncomputable def l025 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.filter (Expr.compose (Expr.byName "arr") Expr.arrayDistinct)
      isNegP)
    Expr.size
noncomputable def r025 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.compose (Expr.filter (Expr.byName "arr") isNegP)
      Expr.arrayDistinct)
    Expr.size

-- round_026 ExistsNegativeNonNullFilterPushdown (LHS predicate runs on a
-- non-null-filtered array, so the bare comparison's none case is
-- unreachable; RHS guard explicit in source)
noncomputable def l026 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.exists (Expr.filter (Expr.byName "arr") Expr.isNotNull)
      (Expr.lt Expr.id (Expr.lit (some 0))))
    (Expr.lit false)
noncomputable def r026 : Expr (Row Sarr) Bool :=
  Expr.coalesce (Expr.exists (Expr.byName "arr") isNegP) (Expr.lit false)

-- round_031 ArrayContainsZeroReverseInvariant
noncomputable def l031 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.arrayContains (Expr.compose (Expr.byName "arr") Expr.reverse)
      (Expr.lit (some 0)))
    (Expr.lit false)
noncomputable def r031 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.arrayContains (Expr.byName "arr") (Expr.lit (some 0)))
    (Expr.lit false)

-- round_034 ArrayExceptEmptyVsDistinctSize:
-- size(array_except(arr, array_repeat(0, 0))) = size(array_distinct(arr))
noncomputable def l034 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.arrayExcept (Expr.byName "arr")
      (Expr.arrayRepeat (Expr.lit (0 : Int)) (Expr.lit 0)))
    Expr.size
noncomputable def r034 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr")
    (Expr.compose Expr.arrayDistinct Expr.size)

-- round_038 ArrayPositionZeroDoubleReverse (both sides 0-based idxOf?,
-- the Spark claim transfers verbatim under the shared convention)
noncomputable def l038 : Expr (Row Sarr) (Option Nat) :=
  Expr.arrayPosition
    (Expr.compose (Expr.byName "arr") (Expr.compose Expr.reverse Expr.reverse))
    (Expr.lit (some 0))
noncomputable def r038 : Expr (Row Sarr) (Option Nat) :=
  Expr.arrayPosition (Expr.byName "arr") (Expr.lit (some 0))

-- round_042 ForallNonNegativeNullsAsTrueVsNonNullFilter (LHS isNull-guarded
-- or never yields a null predicate; RHS runs on non-null elements only)
noncomputable def l042 : Expr (Row Sarr) Bool :=
  Expr.forall (Expr.byName "arr") nullOrNonNegP
noncomputable def r042 : Expr (Row Sarr) Bool :=
  Expr.forall (Expr.filter (Expr.byName "arr") Expr.isNotNull)
    (Expr.ge Expr.id (Expr.lit (some 0)))

-- round_046 ExistsNegativeDistinctInvariant (guard explicit in source)
noncomputable def l046 : Expr (Row Sarr) Bool :=
  Expr.exists (Expr.byName "arr") isNegP
noncomputable def r046 : Expr (Row Sarr) Bool :=
  Expr.exists (Expr.compose (Expr.byName "arr") Expr.arrayDistinct) isNegP

-- round_050 ArrayContainsCoalescedZeroVsExistsNullOrZero. Element-level
-- coalesce(_x, 0) is `when isNull (lit (some 0)) id` at value type
-- `Option Int`; the transformed array then lives at
-- `List (Option (Option Int))` and the needle 0 is `some (some 0)`.
noncomputable def l050 : Expr (Row Sarr) Bool :=
  Expr.arrayContains
    (Expr.transform (Expr.byName "arr")
      (Expr.when Expr.isNull (Expr.lit (some 0)) Expr.id))
    (Expr.lit (some (some 0)))
noncomputable def r050 : Expr (Row Sarr) Bool :=
  Expr.exists (Expr.byName "arr")
    (Expr.or Expr.isNull (Expr.eq Expr.id (Expr.lit (some 0))))

-- round_051 SizeArrayDistinctIdempotent
noncomputable def l051 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr")
    (Expr.compose Expr.arrayDistinct (Expr.compose Expr.arrayDistinct Expr.size))
noncomputable def r051 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr")
    (Expr.compose Expr.arrayDistinct Expr.size)

-- round_052 SizeArrayRepeatNegativeFilterCount (size : Nat feeds
-- arrayRepeat's Int count slot through Castable Nat Int)
noncomputable def l052 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.arrayRepeat (Expr.lit (0 : Int))
      (Expr.compose
        (Expr.compose (Expr.filter (Expr.byName "arr") isNegP) Expr.size)
        Expr.cast))
    Expr.size
noncomputable def r052 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.filter (Expr.byName "arr") isNegP) Expr.size

-- round_053 SizeArrayExceptByDistinctIsZero
noncomputable def l053 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.arrayExcept (Expr.byName "arr")
      (Expr.compose (Expr.byName "arr") Expr.arrayDistinct))
    Expr.size
noncomputable def r053 : Expr (Row Sarr) Nat :=
  Expr.lit 0

-- round_056 SizeZeroNullAwarePartitionVsSize (BEq's `none == some 0 →
-- false` matches Spark's null-drop in the filter context; the isNull
-- disjunct keeps null elements in the second branch exactly as Spark)
noncomputable def l056 : Expr (Row Sarr) Nat :=
  Expr.add
    (Expr.compose
      (Expr.filter (Expr.byName "arr") (Expr.eq Expr.id (Expr.lit (some 0))))
      Expr.size)
    (Expr.compose
      (Expr.filter (Expr.byName "arr")
        (Expr.or Expr.isNull (Expr.ne Expr.id (Expr.lit (some 0)))))
      Expr.size)
noncomputable def r056 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.byName "arr") Expr.size

-- round_058 ExistsNullVsArrayExceptNonNullFilter
noncomputable def l058 : Expr (Row Sarr) Bool :=
  Expr.coalesce (Expr.exists (Expr.byName "arr") Expr.isNull) (Expr.lit false)
noncomputable def r058 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.gt
      (Expr.compose
        (Expr.arrayExcept (Expr.byName "arr")
          (Expr.filter (Expr.byName "arr") Expr.isNotNull))
        Expr.size)
      (Expr.lit 0))
    (Expr.lit false)

-- round_061 ExistsNullDistinctInvariant
noncomputable def l061 : Expr (Row Sarr) Bool :=
  Expr.coalesce (Expr.exists (Expr.byName "arr") Expr.isNull) (Expr.lit false)
noncomputable def r061 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.exists (Expr.compose (Expr.byName "arr") Expr.arrayDistinct)
      Expr.isNull)
    (Expr.lit false)

-- round_065 CountPositiveFilterVsIndicatorTransformFilter (when's
-- guarded condition sends null elements to the otherwise-branch 0,
-- exactly Spark's `when(null > 0, 1).otherwise(0)`)
noncomputable def l065 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.filter (Expr.byName "arr") isPosP) Expr.size
noncomputable def r065 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.transform (Expr.byName "arr")
        (Expr.when isPosP (Expr.lit (1 : Int)) (Expr.lit 0)))
      (Expr.eq Expr.id (Expr.lit (some 1))))
    Expr.size

-- round_067 ExistsNullVsArrayPositionIsNullTransform
-- (found-test rendered as `pos ≠ none`, as in round_007)
noncomputable def l067 : Expr (Row Sarr) Bool :=
  Expr.exists (Expr.byName "arr") Expr.isNull
noncomputable def r067 : Expr (Row Sarr) Bool :=
  Expr.ne
    (Expr.arrayPosition (Expr.transform (Expr.byName "arr") Expr.isNull)
      (Expr.lit (some true)))
    (Expr.lit (none : Option Nat))

-- round_076 SizeArrayExceptNegativesVsDistinctNonNegativeOrNullFilter
noncomputable def l076 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.arrayExcept (Expr.byName "arr")
      (Expr.filter (Expr.byName "arr") isNegP))
    Expr.size
noncomputable def r076 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.compose (Expr.filter (Expr.byName "arr") nullOrNonNegP)
      Expr.arrayDistinct)
    Expr.size

-- round_079 ArrayPositionZeroFlattenSingletonTransform (singleton
-- expansion as in round_021; both sides 0-based idxOf? as in round_038,
-- and the flattened needle is the doubly-wrapped `some (some 0)`)
noncomputable def l079 : Expr (Row Sarr) (Option Nat) :=
  Expr.arrayPosition
    (Expr.compose
      (Expr.arrayCompact
        (Expr.transform (Expr.byName "arr")
          (Expr.consArr Expr.id Expr.nilArr)))
      Expr.flatten)
    (Expr.lit (some (some 0)))
noncomputable def r079 : Expr (Row Sarr) (Option Nat) :=
  Expr.arrayPosition (Expr.byName "arr") (Expr.lit (some 0))

-- round_083 CountNullsViaNegativeComparisonTransformVsFilter. The SQL
-- three-valued `_x < 0` is rendered at value type `Option Bool`:
-- null element → `none`, else `some (v < 0)`. The isNull filter on the
-- transformed array then becomes an equality test against the
-- null-marked element `some none`.
noncomputable def l083 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.filter
      (Expr.transform (Expr.byName "arr")
        (Expr.when Expr.isNull (Expr.lit (none : Option Bool))
          (Expr.when (Expr.lt Expr.id (Expr.lit (some 0)))
            (Expr.lit (some true)) (Expr.lit (some false)))))
      (Expr.eq Expr.id (Expr.lit (some (none : Option Bool)))))
    Expr.size
noncomputable def r083 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.filter (Expr.byName "arr") Expr.isNull) Expr.size

-- round_085 SizeNegativeFilterExceptOriginalIsZero
noncomputable def l085 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.arrayExcept (Expr.filter (Expr.byName "arr") isNegP)
      (Expr.byName "arr"))
    Expr.size
noncomputable def r085 : Expr (Row Sarr) Nat :=
  Expr.lit 0

-- round_087 ArrayPositionZeroVsPredicateTransformPosition (both sides
-- 0-based idxOf? as in round_038; `none == some 0 → false` puts a
-- non-matching `some false` where Spark puts a non-matching null, so
-- the position output is unchanged)
noncomputable def l087 : Expr (Row Sarr) (Option Nat) :=
  Expr.arrayPosition
    (Expr.transform (Expr.byName "arr") (Expr.eq Expr.id (Expr.lit (some 0))))
    (Expr.lit (some true))
noncomputable def r087 : Expr (Row Sarr) (Option Nat) :=
  Expr.arrayPosition (Expr.byName "arr") (Expr.lit (some 0))

-- round_088 ExistsNullVsArrayContainsIsNullTransform
noncomputable def l088 : Expr (Row Sarr) Bool :=
  Expr.coalesce (Expr.exists (Expr.byName "arr") Expr.isNull) (Expr.lit false)
noncomputable def r088 : Expr (Row Sarr) Bool :=
  Expr.coalesce
    (Expr.arrayContains (Expr.transform (Expr.byName "arr") Expr.isNull)
      (Expr.lit (some true)))
    (Expr.lit false)

-- round_093 ExistsNegativeFlattenDoubleRepeatInvariant (doubled
-- expansion as in round_021; over the flattened
-- `List (Option (Option Int))` the null guard is `≠ some none` and the
-- comparison unwraps one Option layer structurally)
noncomputable def l093 : Expr (Row Sarr) Bool :=
  Expr.exists
    (Expr.compose
      (Expr.arrayCompact
        (Expr.transform (Expr.byName "arr")
          (Expr.arrayRepeat Expr.id (Expr.lit 2))))
      Expr.flatten)
    (Expr.and (Expr.ne Expr.id (Expr.lit (some (none : Option Int))))
      (Expr.lt Expr.id (Expr.lit (some (some 0)))))
noncomputable def r093 : Expr (Row Sarr) Bool :=
  Expr.exists (Expr.byName "arr") isNegP

-- round_098 SizeFlattenPairTransformVsDoubleFlatten. LHS: pair
-- expansion as in round_021 (consArr id (consArr id nilArr)). RHS:
-- Spark's flatten(F.array(a, a)) concatenates two possibly-null
-- arrays with null propagation, which is exactly `concatArray a a`
-- (a null operand nulls the whole result in both renderings).
noncomputable def l098 : Expr (Row Sarr) Nat :=
  Expr.compose
    (Expr.arrayCompact
      (Expr.transform (Expr.byName "arr")
        (Expr.consArr Expr.id (Expr.consArr Expr.id Expr.nilArr))))
    (Expr.compose Expr.flatten Expr.size)
noncomputable def r098 : Expr (Row Sarr) Nat :=
  Expr.compose (Expr.concatArray (Expr.byName "arr") (Expr.byName "arr"))
    Expr.size

-- round_099 ForallNonZeroNullsAllowedVsNoCoalescedZero. The empty-array
-- fallback F.array().cast('array<int>') is nilArr; element-level
-- coalesce(_x, 1) is the when-isNull rendering from round_050; the
-- outer ~ is Expr.not composed after arrayContains.
noncomputable def l099 : Expr (Row Sarr) Bool :=
  Expr.forall (Expr.coalesce (Expr.byName "arr") Expr.nilArr)
    (Expr.or Expr.isNull (Expr.ne Expr.id (Expr.lit (some 0))))
noncomputable def r099 : Expr (Row Sarr) Bool :=
  Expr.compose
    (Expr.arrayContains
      (Expr.transform (Expr.coalesce (Expr.byName "arr") Expr.nilArr)
        (Expr.when Expr.isNull (Expr.lit (some 1)) Expr.id))
      (Expr.lit (some (some 0))))
    Expr.not

-- ===== verification battery: pairwise equality on concrete inputs =====

def b0 : Row Sarr := (none, ())
def b1 : Row Sarr := (some [], ())
def b2 : Row Sarr := (some [none], ())
def b3 : Row Sarr := (some [some 0], ())
def b4 : Row Sarr := (some [some (-1)], ())
def b5 : Row Sarr := (some [some (-2), some 3, none, some 0], ())
def b6 : Row Sarr := (some [none, none], ())
def b7 : Row Sarr := (some [some 5, some 5, some (-7), some (-7), none, some 0, some 0], ())
def b8 : Row Sarr := (some [some 3, some 1, some 2], ())

example : runExpr l001 b0 = runExpr r001 b0 := by decide
example : runExpr l001 b1 = runExpr r001 b1 := by decide
example : runExpr l001 b2 = runExpr r001 b2 := by decide
example : runExpr l001 b3 = runExpr r001 b3 := by decide
example : runExpr l001 b4 = runExpr r001 b4 := by decide
example : runExpr l001 b5 = runExpr r001 b5 := by decide
example : runExpr l001 b6 = runExpr r001 b6 := by decide
example : runExpr l001 b7 = runExpr r001 b7 := by decide
example : runExpr l001 b8 = runExpr r001 b8 := by decide
example : runExpr l007 b0 = runExpr r007 b0 := by decide
example : runExpr l007 b1 = runExpr r007 b1 := by decide
example : runExpr l007 b2 = runExpr r007 b2 := by decide
example : runExpr l007 b3 = runExpr r007 b3 := by decide
example : runExpr l007 b4 = runExpr r007 b4 := by decide
example : runExpr l007 b5 = runExpr r007 b5 := by decide
example : runExpr l007 b6 = runExpr r007 b6 := by decide
example : runExpr l007 b7 = runExpr r007 b7 := by decide
example : runExpr l007 b8 = runExpr r007 b8 := by decide
example : runExpr l009 b0 = none := by decide
example : runExpr l009 b1 = runExpr r009 b1 := by decide
example : runExpr l009 b2 = runExpr r009 b2 := by decide
example : runExpr l009 b3 = runExpr r009 b3 := by decide
example : runExpr l009 b4 = runExpr r009 b4 := by decide
example : runExpr l009 b5 = runExpr r009 b5 := by decide
example : runExpr l009 b6 = runExpr r009 b6 := by decide
example : runExpr l009 b7 = runExpr r009 b7 := by decide
example : runExpr l009 b8 = runExpr r009 b8 := by decide
example : runExpr l012 b0 = runExpr r012 b0 := by decide
example : runExpr l012 b1 = runExpr r012 b1 := by decide
example : runExpr l012 b2 = runExpr r012 b2 := by decide
example : runExpr l012 b3 = runExpr r012 b3 := by decide
example : runExpr l012 b4 = runExpr r012 b4 := by decide
example : runExpr l012 b5 = runExpr r012 b5 := by decide
example : runExpr l012 b6 = runExpr r012 b6 := by decide
example : runExpr l012 b7 = runExpr r012 b7 := by decide
example : runExpr l012 b8 = runExpr r012 b8 := by decide
example : runExpr l013 b0 = runExpr r013 b0 := by decide
example : runExpr l013 b1 = runExpr r013 b1 := by decide
example : runExpr l013 b2 = runExpr r013 b2 := by decide
example : runExpr l013 b3 = runExpr r013 b3 := by decide
example : runExpr l013 b4 = runExpr r013 b4 := by decide
example : runExpr l013 b5 = runExpr r013 b5 := by decide
example : runExpr l013 b6 = runExpr r013 b6 := by decide
example : runExpr l013 b7 = runExpr r013 b7 := by decide
example : runExpr l013 b8 = runExpr r013 b8 := by decide
example : runExpr l015 b0 = runExpr r015 b0 := by decide
example : runExpr l015 b1 = runExpr r015 b1 := by decide
example : runExpr l015 b2 = runExpr r015 b2 := by decide
example : runExpr l015 b3 = runExpr r015 b3 := by decide
example : runExpr l015 b4 = runExpr r015 b4 := by decide
example : runExpr l015 b5 = runExpr r015 b5 := by decide
example : runExpr l015 b6 = runExpr r015 b6 := by decide
example : runExpr l015 b7 = runExpr r015 b7 := by decide
example : runExpr l015 b8 = runExpr r015 b8 := by decide
example : runExpr l018 b0 = runExpr r018 b0 := by decide
example : runExpr l018 b1 = runExpr r018 b1 := by decide
example : runExpr l018 b2 = runExpr r018 b2 := by decide
example : runExpr l018 b3 = runExpr r018 b3 := by decide
example : runExpr l018 b4 = runExpr r018 b4 := by decide
example : runExpr l018 b5 = runExpr r018 b5 := by decide
example : runExpr l018 b6 = runExpr r018 b6 := by decide
example : runExpr l018 b7 = runExpr r018 b7 := by decide
example : runExpr l018 b8 = runExpr r018 b8 := by decide
example : runExpr l019 b0 = runExpr r019 b0 := by decide
example : runExpr l019 b1 = runExpr r019 b1 := by decide
example : runExpr l019 b2 = runExpr r019 b2 := by decide
example : runExpr l019 b3 = runExpr r019 b3 := by decide
example : runExpr l019 b4 = runExpr r019 b4 := by decide
example : runExpr l019 b5 = runExpr r019 b5 := by decide
example : runExpr l019 b6 = runExpr r019 b6 := by decide
example : runExpr l019 b7 = runExpr r019 b7 := by decide
example : runExpr l019 b8 = runExpr r019 b8 := by decide
example : runExpr l021 b0 = runExpr r021 b0 := by decide
example : runExpr l021 b1 = runExpr r021 b1 := by decide
example : runExpr l021 b2 = runExpr r021 b2 := by decide
example : runExpr l021 b3 = runExpr r021 b3 := by decide
example : runExpr l021 b4 = runExpr r021 b4 := by decide
example : runExpr l021 b5 = runExpr r021 b5 := by decide
example : runExpr l021 b6 = runExpr r021 b6 := by decide
example : runExpr l021 b7 = runExpr r021 b7 := by decide
example : runExpr l021 b8 = runExpr r021 b8 := by decide
example : runExpr l022 b0 = runExpr r022 b0 := by decide
example : runExpr l022 b1 = runExpr r022 b1 := by decide
example : runExpr l022 b2 = runExpr r022 b2 := by decide
example : runExpr l022 b3 = runExpr r022 b3 := by decide
example : runExpr l022 b4 = runExpr r022 b4 := by decide
example : runExpr l022 b5 = runExpr r022 b5 := by decide
example : runExpr l022 b6 = runExpr r022 b6 := by decide
example : runExpr l022 b7 = runExpr r022 b7 := by decide
example : runExpr l022 b8 = runExpr r022 b8 := by decide
example : runExpr l023 b0 = runExpr r023 b0 := by decide
example : runExpr l023 b1 = runExpr r023 b1 := by decide
example : runExpr l023 b2 = runExpr r023 b2 := by decide
example : runExpr l023 b3 = runExpr r023 b3 := by decide
example : runExpr l023 b4 = runExpr r023 b4 := by decide
example : runExpr l023 b5 = runExpr r023 b5 := by decide
example : runExpr l023 b6 = runExpr r023 b6 := by decide
example : runExpr l023 b7 = runExpr r023 b7 := by decide
example : runExpr l023 b8 = runExpr r023 b8 := by decide
example : runExpr l024 b0 = runExpr r024 b0 := by decide
example : runExpr l024 b1 = runExpr r024 b1 := by decide
example : runExpr l024 b2 = runExpr r024 b2 := by decide
example : runExpr l024 b3 = runExpr r024 b3 := by decide
example : runExpr l024 b4 = runExpr r024 b4 := by decide
example : runExpr l024 b5 = runExpr r024 b5 := by decide
example : runExpr l024 b6 = runExpr r024 b6 := by decide
example : runExpr l024 b7 = runExpr r024 b7 := by decide
example : runExpr l024 b8 = runExpr r024 b8 := by decide
example : runExpr l025 b0 = runExpr r025 b0 := by decide
example : runExpr l025 b1 = runExpr r025 b1 := by decide
example : runExpr l025 b2 = runExpr r025 b2 := by decide
example : runExpr l025 b3 = runExpr r025 b3 := by decide
example : runExpr l025 b4 = runExpr r025 b4 := by decide
example : runExpr l025 b5 = runExpr r025 b5 := by decide
example : runExpr l025 b6 = runExpr r025 b6 := by decide
example : runExpr l025 b7 = runExpr r025 b7 := by decide
example : runExpr l025 b8 = runExpr r025 b8 := by decide
example : runExpr l026 b0 = runExpr r026 b0 := by decide
example : runExpr l026 b1 = runExpr r026 b1 := by decide
example : runExpr l026 b2 = runExpr r026 b2 := by decide
example : runExpr l026 b3 = runExpr r026 b3 := by decide
example : runExpr l026 b4 = runExpr r026 b4 := by decide
example : runExpr l026 b5 = runExpr r026 b5 := by decide
example : runExpr l026 b6 = runExpr r026 b6 := by decide
example : runExpr l026 b7 = runExpr r026 b7 := by decide
example : runExpr l026 b8 = runExpr r026 b8 := by decide
example : runExpr l031 b0 = runExpr r031 b0 := by decide
example : runExpr l031 b1 = runExpr r031 b1 := by decide
example : runExpr l031 b2 = runExpr r031 b2 := by decide
example : runExpr l031 b3 = runExpr r031 b3 := by decide
example : runExpr l031 b4 = runExpr r031 b4 := by decide
example : runExpr l031 b5 = runExpr r031 b5 := by decide
example : runExpr l031 b6 = runExpr r031 b6 := by decide
example : runExpr l031 b7 = runExpr r031 b7 := by decide
example : runExpr l031 b8 = runExpr r031 b8 := by decide
example : runExpr l034 b0 = runExpr r034 b0 := by decide
example : runExpr l034 b1 = runExpr r034 b1 := by decide
example : runExpr l034 b2 = runExpr r034 b2 := by decide
example : runExpr l034 b3 = runExpr r034 b3 := by decide
example : runExpr l034 b4 = runExpr r034 b4 := by decide
example : runExpr l034 b5 = runExpr r034 b5 := by decide
example : runExpr l034 b6 = runExpr r034 b6 := by decide
example : runExpr l034 b7 = runExpr r034 b7 := by decide
example : runExpr l034 b8 = runExpr r034 b8 := by decide
example : runExpr l038 b0 = runExpr r038 b0 := by decide
example : runExpr l038 b1 = runExpr r038 b1 := by decide
example : runExpr l038 b2 = runExpr r038 b2 := by decide
example : runExpr l038 b3 = runExpr r038 b3 := by decide
example : runExpr l038 b4 = runExpr r038 b4 := by decide
example : runExpr l038 b5 = runExpr r038 b5 := by decide
example : runExpr l038 b6 = runExpr r038 b6 := by decide
example : runExpr l038 b7 = runExpr r038 b7 := by decide
example : runExpr l038 b8 = runExpr r038 b8 := by decide
example : runExpr l042 b0 = runExpr r042 b0 := by decide
example : runExpr l042 b1 = runExpr r042 b1 := by decide
example : runExpr l042 b2 = runExpr r042 b2 := by decide
example : runExpr l042 b3 = runExpr r042 b3 := by decide
example : runExpr l042 b4 = runExpr r042 b4 := by decide
example : runExpr l042 b5 = runExpr r042 b5 := by decide
example : runExpr l042 b6 = runExpr r042 b6 := by decide
example : runExpr l042 b7 = runExpr r042 b7 := by decide
example : runExpr l042 b8 = runExpr r042 b8 := by decide
example : runExpr l046 b0 = runExpr r046 b0 := by decide
example : runExpr l046 b1 = runExpr r046 b1 := by decide
example : runExpr l046 b2 = runExpr r046 b2 := by decide
example : runExpr l046 b3 = runExpr r046 b3 := by decide
example : runExpr l046 b4 = runExpr r046 b4 := by decide
example : runExpr l046 b5 = runExpr r046 b5 := by decide
example : runExpr l046 b6 = runExpr r046 b6 := by decide
example : runExpr l046 b7 = runExpr r046 b7 := by decide
example : runExpr l046 b8 = runExpr r046 b8 := by decide
example : runExpr l050 b0 = runExpr r050 b0 := by decide
example : runExpr l050 b1 = runExpr r050 b1 := by decide
example : runExpr l050 b2 = runExpr r050 b2 := by decide
example : runExpr l050 b3 = runExpr r050 b3 := by decide
example : runExpr l050 b4 = runExpr r050 b4 := by decide
example : runExpr l050 b5 = runExpr r050 b5 := by decide
example : runExpr l050 b6 = runExpr r050 b6 := by decide
example : runExpr l050 b7 = runExpr r050 b7 := by decide
example : runExpr l050 b8 = runExpr r050 b8 := by decide
example : runExpr l051 b0 = runExpr r051 b0 := by decide
example : runExpr l051 b1 = runExpr r051 b1 := by decide
example : runExpr l051 b2 = runExpr r051 b2 := by decide
example : runExpr l051 b3 = runExpr r051 b3 := by decide
example : runExpr l051 b4 = runExpr r051 b4 := by decide
example : runExpr l051 b5 = runExpr r051 b5 := by decide
example : runExpr l051 b6 = runExpr r051 b6 := by decide
example : runExpr l051 b7 = runExpr r051 b7 := by decide
example : runExpr l051 b8 = runExpr r051 b8 := by decide
example : runExpr l052 b0 = runExpr r052 b0 := by decide
example : runExpr l052 b1 = runExpr r052 b1 := by decide
example : runExpr l052 b2 = runExpr r052 b2 := by decide
example : runExpr l052 b3 = runExpr r052 b3 := by decide
example : runExpr l052 b4 = runExpr r052 b4 := by decide
example : runExpr l052 b5 = runExpr r052 b5 := by decide
example : runExpr l052 b6 = runExpr r052 b6 := by decide
example : runExpr l052 b7 = runExpr r052 b7 := by decide
example : runExpr l052 b8 = runExpr r052 b8 := by decide
example : runExpr l053 b0 = none := by decide
example : runExpr l053 b1 = runExpr r053 b1 := by decide
example : runExpr l053 b2 = runExpr r053 b2 := by decide
example : runExpr l053 b3 = runExpr r053 b3 := by decide
example : runExpr l053 b4 = runExpr r053 b4 := by decide
example : runExpr l053 b5 = runExpr r053 b5 := by decide
example : runExpr l053 b6 = runExpr r053 b6 := by decide
example : runExpr l053 b7 = runExpr r053 b7 := by decide
example : runExpr l053 b8 = runExpr r053 b8 := by decide
example : runExpr l056 b0 = runExpr r056 b0 := by decide
example : runExpr l056 b1 = runExpr r056 b1 := by decide
example : runExpr l056 b2 = runExpr r056 b2 := by decide
example : runExpr l056 b3 = runExpr r056 b3 := by decide
example : runExpr l056 b4 = runExpr r056 b4 := by decide
example : runExpr l056 b5 = runExpr r056 b5 := by decide
example : runExpr l056 b6 = runExpr r056 b6 := by decide
example : runExpr l056 b7 = runExpr r056 b7 := by decide
example : runExpr l056 b8 = runExpr r056 b8 := by decide
example : runExpr l058 b0 = runExpr r058 b0 := by decide
example : runExpr l058 b1 = runExpr r058 b1 := by decide
example : runExpr l058 b2 = runExpr r058 b2 := by decide
example : runExpr l058 b3 = runExpr r058 b3 := by decide
example : runExpr l058 b4 = runExpr r058 b4 := by decide
example : runExpr l058 b5 = runExpr r058 b5 := by decide
example : runExpr l058 b6 = runExpr r058 b6 := by decide
example : runExpr l058 b7 = runExpr r058 b7 := by decide
example : runExpr l058 b8 = runExpr r058 b8 := by decide
example : runExpr l061 b0 = runExpr r061 b0 := by decide
example : runExpr l061 b1 = runExpr r061 b1 := by decide
example : runExpr l061 b2 = runExpr r061 b2 := by decide
example : runExpr l061 b3 = runExpr r061 b3 := by decide
example : runExpr l061 b4 = runExpr r061 b4 := by decide
example : runExpr l061 b5 = runExpr r061 b5 := by decide
example : runExpr l061 b6 = runExpr r061 b6 := by decide
example : runExpr l061 b7 = runExpr r061 b7 := by decide
example : runExpr l061 b8 = runExpr r061 b8 := by decide
example : runExpr l065 b0 = runExpr r065 b0 := by decide
example : runExpr l065 b1 = runExpr r065 b1 := by decide
example : runExpr l065 b2 = runExpr r065 b2 := by decide
example : runExpr l065 b3 = runExpr r065 b3 := by decide
example : runExpr l065 b4 = runExpr r065 b4 := by decide
example : runExpr l065 b5 = runExpr r065 b5 := by decide
example : runExpr l065 b6 = runExpr r065 b6 := by decide
example : runExpr l065 b7 = runExpr r065 b7 := by decide
example : runExpr l065 b8 = runExpr r065 b8 := by decide
example : runExpr l067 b0 = runExpr r067 b0 := by decide
example : runExpr l067 b1 = runExpr r067 b1 := by decide
example : runExpr l067 b2 = runExpr r067 b2 := by decide
example : runExpr l067 b3 = runExpr r067 b3 := by decide
example : runExpr l067 b4 = runExpr r067 b4 := by decide
example : runExpr l067 b5 = runExpr r067 b5 := by decide
example : runExpr l067 b6 = runExpr r067 b6 := by decide
example : runExpr l067 b7 = runExpr r067 b7 := by decide
example : runExpr l067 b8 = runExpr r067 b8 := by decide
example : runExpr l076 b0 = runExpr r076 b0 := by decide
example : runExpr l076 b1 = runExpr r076 b1 := by decide
example : runExpr l076 b2 = runExpr r076 b2 := by decide
example : runExpr l076 b3 = runExpr r076 b3 := by decide
example : runExpr l076 b4 = runExpr r076 b4 := by decide
example : runExpr l076 b5 = runExpr r076 b5 := by decide
example : runExpr l076 b6 = runExpr r076 b6 := by decide
example : runExpr l076 b7 = runExpr r076 b7 := by decide
example : runExpr l076 b8 = runExpr r076 b8 := by decide
example : runExpr l079 b0 = runExpr r079 b0 := by decide
example : runExpr l079 b1 = runExpr r079 b1 := by decide
example : runExpr l079 b2 = runExpr r079 b2 := by decide
example : runExpr l079 b3 = runExpr r079 b3 := by decide
example : runExpr l079 b4 = runExpr r079 b4 := by decide
example : runExpr l079 b5 = runExpr r079 b5 := by decide
example : runExpr l079 b6 = runExpr r079 b6 := by decide
example : runExpr l079 b7 = runExpr r079 b7 := by decide
example : runExpr l079 b8 = runExpr r079 b8 := by decide
example : runExpr l083 b0 = runExpr r083 b0 := by decide
example : runExpr l083 b1 = runExpr r083 b1 := by decide
example : runExpr l083 b2 = runExpr r083 b2 := by decide
example : runExpr l083 b3 = runExpr r083 b3 := by decide
example : runExpr l083 b4 = runExpr r083 b4 := by decide
example : runExpr l083 b5 = runExpr r083 b5 := by decide
example : runExpr l083 b6 = runExpr r083 b6 := by decide
example : runExpr l083 b7 = runExpr r083 b7 := by decide
example : runExpr l083 b8 = runExpr r083 b8 := by decide
example : runExpr l085 b0 = none := by decide
example : runExpr l085 b1 = runExpr r085 b1 := by decide
example : runExpr l085 b2 = runExpr r085 b2 := by decide
example : runExpr l085 b3 = runExpr r085 b3 := by decide
example : runExpr l085 b4 = runExpr r085 b4 := by decide
example : runExpr l085 b5 = runExpr r085 b5 := by decide
example : runExpr l085 b6 = runExpr r085 b6 := by decide
example : runExpr l085 b7 = runExpr r085 b7 := by decide
example : runExpr l085 b8 = runExpr r085 b8 := by decide
example : runExpr l087 b0 = runExpr r087 b0 := by decide
example : runExpr l087 b1 = runExpr r087 b1 := by decide
example : runExpr l087 b2 = runExpr r087 b2 := by decide
example : runExpr l087 b3 = runExpr r087 b3 := by decide
example : runExpr l087 b4 = runExpr r087 b4 := by decide
example : runExpr l087 b5 = runExpr r087 b5 := by decide
example : runExpr l087 b6 = runExpr r087 b6 := by decide
example : runExpr l087 b7 = runExpr r087 b7 := by decide
example : runExpr l087 b8 = runExpr r087 b8 := by decide
example : runExpr l088 b0 = runExpr r088 b0 := by decide
example : runExpr l088 b1 = runExpr r088 b1 := by decide
example : runExpr l088 b2 = runExpr r088 b2 := by decide
example : runExpr l088 b3 = runExpr r088 b3 := by decide
example : runExpr l088 b4 = runExpr r088 b4 := by decide
example : runExpr l088 b5 = runExpr r088 b5 := by decide
example : runExpr l088 b6 = runExpr r088 b6 := by decide
example : runExpr l088 b7 = runExpr r088 b7 := by decide
example : runExpr l088 b8 = runExpr r088 b8 := by decide
example : runExpr l093 b0 = runExpr r093 b0 := by decide
example : runExpr l093 b1 = runExpr r093 b1 := by decide
example : runExpr l093 b2 = runExpr r093 b2 := by decide
example : runExpr l093 b3 = runExpr r093 b3 := by decide
example : runExpr l093 b4 = runExpr r093 b4 := by decide
example : runExpr l093 b5 = runExpr r093 b5 := by decide
example : runExpr l093 b6 = runExpr r093 b6 := by decide
example : runExpr l093 b7 = runExpr r093 b7 := by decide
example : runExpr l093 b8 = runExpr r093 b8 := by decide
example : runExpr l098 b0 = runExpr r098 b0 := by decide
example : runExpr l098 b1 = runExpr r098 b1 := by decide
example : runExpr l098 b2 = runExpr r098 b2 := by decide
example : runExpr l098 b3 = runExpr r098 b3 := by decide
example : runExpr l098 b4 = runExpr r098 b4 := by decide
example : runExpr l098 b5 = runExpr r098 b5 := by decide
example : runExpr l098 b6 = runExpr r098 b6 := by decide
example : runExpr l098 b7 = runExpr r098 b7 := by decide
example : runExpr l098 b8 = runExpr r098 b8 := by decide
example : runExpr l099 b0 = runExpr r099 b0 := by decide
example : runExpr l099 b1 = runExpr r099 b1 := by decide
example : runExpr l099 b2 = runExpr r099 b2 := by decide
example : runExpr l099 b3 = runExpr r099 b3 := by decide
example : runExpr l099 b4 = runExpr r099 b4 := by decide
example : runExpr l099 b5 = runExpr r099 b5 := by decide
example : runExpr l099 b6 = runExpr r099 b6 := by decide
example : runExpr l099 b7 = runExpr r099 b7 := by decide
example : runExpr l099 b8 = runExpr r099 b8 := by decide

-- ===== pinned Spark ground-truth values (hand-derived; conventions:
-- size = Nat, position = 0-based idxOf? with none = Spark 0) =====
example : runExpr l001 b5 = some 4 := by decide
example : runExpr l007 b5 = some true := by decide
example : runExpr l007 b6 = some false := by decide
example : runExpr l007 b8 = some false := by decide
example : runExpr l012 b5 = some 1 := by decide
example : runExpr l021 b5 = some 4 := by decide
example : runExpr l022 b5 = some 3 := by decide
example : runExpr l023 b5 = some 1 := by decide
example : runExpr l034 b7 = some 4 := by decide
example : runExpr l038 b5 = some (some 3) := by decide
example : runExpr l038 b8 = some none := by decide
example : runExpr l050 b6 = some true := by decide
example : runExpr l050 b8 = some false := by decide
example : runExpr l052 b5 = some 1 := by decide
example : runExpr l056 b5 = some 4 := by decide
example : runExpr l058 b6 = some true := by decide
example : runExpr l065 b5 = some 1 := by decide
example : runExpr l067 b5 = some true := by decide
example : runExpr l067 b8 = some false := by decide
example : runExpr l076 b7 = some 3 := by decide
example : runExpr l079 b5 = some (some 3) := by decide
example : runExpr l083 b5 = some 1 := by decide
example : runExpr l083 b6 = some 2 := by decide
example : runExpr l087 b5 = some (some 3) := by decide
example : runExpr l087 b8 = some none := by decide
example : runExpr l093 b5 = some true := by decide
example : runExpr l093 b2 = some false := by decide
example : runExpr l098 b5 = some 8 := by decide
example : runExpr l098 b0 = none := by decide
example : runExpr l099 b0 = some true := by decide
example : runExpr l099 b5 = some false := by decide
example : runExpr l099 b2 = some true := by decide

end HOEScopeCheck
