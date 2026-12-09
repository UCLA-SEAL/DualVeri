import LeanDBProof.PropertySkeleton.Bundle.HOE

namespace LeanDBProof.Corollary.Bundle.HOE
open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

/-! # HOE instance: `size_reverse` (bundled form)

  Catalog entry: `size_reverse` (HOE,
  `proof_pipeline/candidate_generation/hoe/catalog`, from
  agentic-PBT/PS1 round_001).

  - `lhs_expr`: `F.size(F.reverse(F.col('arr')))`
  - `rhs_expr`: `F.size(F.col('arr'))`

  Reversing an array changes only element order, never cardinality, so
  both sides compute the array's length. -/

/-- Column-level LHS Expr: `size(reverse(arr))`. -/
def sizeReverseLhs : Expr (List (Option Int)) Nat :=
  Expr.compose Expr.reverse Expr.size

/-- Column-level RHS Expr: `size(arr)`. -/
def sizeReverseRhs : Expr (List (Option Int)) Nat :=
  Expr.size

/-- Column-level equivalence: `List.length_reverse`. -/
theorem sizeReverse_funcEq : sizeReverseLhs ≃ sizeReverseRhs := by
  intro l
  change some l.reverse.length = some l.length
  rw [List.length_reverse]

/-! ## Bundled entry

  `sizeReverse : HoePair (List (Option Int)) Nat` packages
  `sizeReverseLhs`, `sizeReverseRhs`, and `sizeReverse_funcEq`.
  Pipeline-level facts follow from the per-DFOp methods on `HoePair`:

    sizeReverse.rewriteWithColumnUpdate col_name pre post input
    sizeReverse.rewriteWithColumnAdd    in_name out_name pre post input
    sizeReverse.rewriteSelect           in_name out_name pre post input
    sizeReverse.rewriteOrderBy          in_name ascending pre post input
    sizeReverse.rewriteGroupBy          in_name out_name pre post input
    sizeReverse.rewriteDropDuplicates   in_name key_name pre post input -/

def sizeReverse : HoePair (List (Option Int)) Nat where
  lhs := sizeReverseLhs
  rhs := sizeReverseRhs
  funcEq := sizeReverse_funcEq

end LeanDBProof.Corollary.Bundle.HOE
