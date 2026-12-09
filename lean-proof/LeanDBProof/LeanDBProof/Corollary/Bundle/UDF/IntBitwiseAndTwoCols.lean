import LeanDBProof.PropertySkeleton.Bundle.UDF

namespace LeanDBProof.Corollary.Bundle.UDF
open LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle

/-! # UDF instance: `int_bitwise_and_two_cols`

  Catalog entry: `int_bitwise_and_two_cols` — the binary (two-column)
  counterpart to `int_bitwise_not`.

  - `builtin_call`: `col1.bitwiseAND(col2)`
  - `udf_lambda`: `lambda x, y: None if x is None or y is None
    else x & y`.

  Shape: `Expr (Int × Int) Int` (product carrier). Applicable ops: 6
  (`withColumnUpdate` / `withColumnAdd` / `select` / `orderBy` /
  `groupBy` / `dropDuplicates`); `filter` is N/A (output is `Int`).

  `Expr.bitwiseAnd Expr.fst Expr.snd` reads the product's components
  with the genuine primitive; its `runExpr` reduces to
  `some (Int.land p.1 p.2)`, matching the UDF lambda exactly — so
  `funcEq` is `rfl`. -/

/-- Column-level builtin Expr: `bitwiseAND` over the two paired cells. -/
def bitwiseAndBuiltin : Expr (Int × Int) Int :=
  Expr.bitwiseAnd Expr.fst Expr.snd

/-- Column-level UDF Expr wrapping `fun (x, y) => x & y`. -/
def bitwiseAndUdf : Expr (Int × Int) Int :=
  Expr.udf "int_bitwise_and_two_cols"
    (fun p : Int × Int => some (Int.land p.1 p.2))

/-- Column-level equivalence: both `runExpr`s reduce to
    `some (Int.land p.1 p.2)`. -/
theorem bitwiseAnd_funcEq : bitwiseAndUdf ≃ bitwiseAndBuiltin :=
  fun _ => rfl

/-! ## Bundled entry

  `bitwiseAnd : UdfPair2 Int Int Int` packages the builtin/UDF Exprs
  and `bitwiseAnd_funcEq`. Pipeline-level facts follow from the
  per-DFOp methods on `UdfPair2`:

    bitwiseAnd.rewriteWithColumnUpdate target n1 n2 pre post input
    bitwiseAnd.rewriteWithColumnAdd    n1 n2 out   pre post input
    bitwiseAnd.rewriteSelect           n1 n2 out   pre post input
    bitwiseAnd.rewriteOrderBy          n1 n2 asc   pre post input
    bitwiseAnd.rewriteGroupBy          n1 n2 out   pre post input
    bitwiseAnd.rewriteDropDuplicates   n1 n2 key   pre post input -/

def bitwiseAnd : UdfPair2 Int Int Int where
  builtin := bitwiseAndBuiltin
  udf     := bitwiseAndUdf
  funcEq  := bitwiseAnd_funcEq

end LeanDBProof.Corollary.Bundle.UDF
