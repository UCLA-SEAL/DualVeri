import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof.Corollary.Bundle.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

/-! # UDF instance: `int_bitwise_not`

  Catalog entry: `int_bitwise_not`.

  - `builtin_call`: `F.bitwiseNOT(col)`
  - `udf_lambda` (essentially): bitwise NOT, i.e. `~n = -n - 1`
    (two's-complement complement under arbitrary-precision `Int`).

  Shape: `Expr Int Int` (self-typed). Applicable ops: 6
  (`withColumnUpdate` / `withColumnAdd` / `select` / `orderBy` /
  `groupBy` / `dropDuplicates`).

  `Expr.bitwiseNot` is the atomic DSL ctor; its `runExpr` reduces to
  `some (-input - 1)`, matching the UDF lambda exactly — `funcEq` is
  `rfl`. -/

/-- Column-level builtin Expr: `F.bitwiseNOT`. -/
def bitwiseNotBuiltin : Expr Int Int := Expr.bitwiseNot

/-- Column-level UDF Expr wrapping `fun n => -n - 1`. -/
def bitwiseNotUdf : Expr Int Int :=
  Expr.udf "int_bitwise_not" (fun n : Int => some (-n - 1))

/-- Column-level equivalence: both `runExpr`s reduce to
    `some (-n - 1)`. -/
theorem bitwiseNot_funcEq : bitwiseNotUdf ≃ bitwiseNotBuiltin :=
  fun _ => rfl

/-! ## Bundled entry

  `bitwiseNot : UdfPair Int Int` packages `bitwiseNotBuiltin`,
  `bitwiseNotUdf`, and `bitwiseNot_funcEq`. Pipeline-level facts
  follow from the per-DFOp methods on `UdfPair`:

    bitwiseNot.rewriteWithColumnUpdate col_name pre post input
    bitwiseNot.rewriteWithColumnAdd    in_name out_name pre post input
    bitwiseNot.rewriteSelect           in_name out_name pre post input
    bitwiseNot.rewriteOrderBy          in_name ascending pre post input
    bitwiseNot.rewriteGroupBy          in_name out_name pre post input
    bitwiseNot.rewriteDropDuplicates   in_name key_name pre post input -/

def bitwiseNot : UdfPair Int Int where
  builtin := bitwiseNotBuiltin
  udf     := bitwiseNotUdf
  funcEq  := bitwiseNot_funcEq

end LeanDBProof.Corollary.Bundle.UDF
