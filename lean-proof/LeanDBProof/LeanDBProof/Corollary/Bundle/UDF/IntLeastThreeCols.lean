import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof.Corollary.Bundle.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

/-! # UDF instance: `int_least_three_cols`

  Synthetic *strict* three-column demonstrator for the ternary UDF
  skeleton — the null-propagating 3-arg analogue of
  `int_least_two_cols`.

  - `builtin_call`: `least(col1, col2, col3)` (strict)
  - `udf_lambda`: `lambda x, y, z: min(x, y, z)`.

  Shape: `Expr (Int × Int × Int) Int` (product carrier). Applicable
  ops: 6 (`filter` N/A — output is `Int`).

  NOTE — not a verbatim catalog entry; the catalog's three-column
  least is NaN/null-inspecting and deferred to an option-preserving
  carrier. See the Raw companion for the full note. -/

/-- Column-level builtin Expr: strict 3-way `least`. -/
def leastBuiltin : Expr (Int × Int × Int) Int :=
  Expr.least (Expr.least Expr.fst (Expr.compose Expr.snd Expr.fst))
    (Expr.compose Expr.snd Expr.snd)

/-- Column-level UDF Expr wrapping `fun (x, y, z) => min (min x y) z`. -/
def leastUdf : Expr (Int × Int × Int) Int :=
  Expr.udf "int_least_three_cols"
    (fun p : Int × Int × Int => some (min (min p.1 p.2.1) p.2.2))

/-- Column-level equivalence: both `runExpr`s reduce to
    `some (min (min p.1 p.2.1) p.2.2)`. -/
theorem least_funcEq : leastUdf ≃ leastBuiltin :=
  fun _ => rfl

/-! ## Bundled entry

  `least : UdfPair3 Int Int Int Int` packages the builtin/UDF Exprs
  and `least_funcEq`. Pipeline-level facts follow from the per-DFOp
  methods on `UdfPair3`:

    least.rewriteWithColumnUpdate target n1 n2 n3 pre post input
    least.rewriteWithColumnAdd    n1 n2 n3 out   pre post input
    least.rewriteSelect           n1 n2 n3 out   pre post input
    least.rewriteOrderBy          n1 n2 n3 asc   pre post input
    least.rewriteGroupBy          n1 n2 n3 out   pre post input
    least.rewriteDropDuplicates   n1 n2 n3 key   pre post input -/

def least : UdfPair3 Int Int Int Int where
  builtin := leastBuiltin
  udf     := leastUdf
  funcEq  := least_funcEq

end LeanDBProof.Corollary.Bundle.UDF
