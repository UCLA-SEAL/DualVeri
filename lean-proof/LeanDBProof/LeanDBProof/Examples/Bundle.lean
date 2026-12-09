import LeanDBProof.Corollary.Bundle.Decomp.Max
import LeanDBProof.Corollary.Bundle.UDF.IntBitwiseNot
import LeanDBProof.Corollary.Bundle.Card.Filter
import LeanDBProof.Examples.Data

namespace LeanDBProof
open LeanDBProof.PropertySkeleton.Bundle
open LeanDBProof.Corollary.Bundle.Decomp
open LeanDBProof.Corollary.Bundle.UDF
open LeanDBProof.Corollary.Bundle.Card

/-! # Bundle usage examples

  Each pipeline-level fact below is obtained as a single dot-call on
  a bundle term:

  - `(<aggDecomp …>).replace`  — pipeline-level decomposition
                                  law for an aggregator
  - `<udfPair>.rewrite<Op>`    — pipeline-level UDF substitution
                                  under a chosen `DFOp` ctor
  - `(<cardSpec> …).replace`   — pipeline-level cardinality law
                                  for a workload suffix

  Statements are written using the bundle's projections
  (`.agg / .recombine / .rel` and `.builtin / .udf`). These are
  definitionally equal to the corresponding underlying definitions
  (e.g. `(maxDecomp "age").agg ≡ maxAgg "age"`), so call sites that
  reference the underlying names work just as well. -/

/-! ## Decomp: `(maxDecomp …).replace`

  Global max of `"age"` is `rel`-related to the recombined per-
  `"city"` max of `"age"`, for any prefix pipeline producing a
  `Database PersonSchema`.

  A typed `abbrev` alias pins the bundle's schema parameters so
  Lean has the `RowSchema` it needs for `FindCol` synthesis at
  the example's statement site. -/

private noncomputable abbrev personAgeMax :
    DecompTriple PersonSchema (MaxSchema Nat) (MaxSchema Nat) :=
  maxDecomp "age"

example
    (pre : Pipeline Unit (Database PersonSchema))
    (input : Unit) :
    personAgeMax.rel
      (runExpr personAgeMax.agg (runPipeline pre input))
      (personAgeMax.recombine (runPipeline
        (pre +++ .consOp
          (.groupBy
            (Expr.consRow "city" (Expr.byName "city") Expr.nilRow))
          (.consOp (.agg personAgeMax.agg) .nil)) input)) :=
  personAgeMax.replace
    (Expr.consRow "city" (Expr.byName "city") Expr.nilRow)
    pre input

/-! ### Custom output column name

  `maxDecomp` takes an `outName` parameter (default `"max"`). Passing
  a different value renames the alias under which the max value lives
  in the result schema — analogous to PySpark
  `F.max("age").alias("max_age")`. -/

private noncomputable abbrev personAgeMaxAliased :
    DecompTriple PersonSchema
      (MaxSchema Nat "max_age") (MaxSchema Nat "max_age") :=
  maxDecomp "age" (outName := "max_age")

example
    (pre : Pipeline Unit (Database PersonSchema))
    (input : Unit) :
    personAgeMaxAliased.rel
      (runExpr personAgeMaxAliased.agg (runPipeline pre input))
      (personAgeMaxAliased.recombine (runPipeline
        (pre +++ .consOp
          (.groupBy
            (Expr.consRow "city" (Expr.byName "city") Expr.nilRow))
          (.consOp (.agg personAgeMaxAliased.agg) .nil)) input)) :=
  personAgeMaxAliased.replace
    (Expr.consRow "city" (Expr.byName "city") Expr.nilRow)
    pre input

/-! ## UDF bundle: `bitwiseNot.rewrite<Op>` -/

abbrev IntBitColSchema : Schema := [⟨"n", Int⟩]

/-! Replacing the builtin with the UDF inside `DFOp.withColumnAdd`
    (`m := bitwiseNot(n)`) leaves the pipeline's runtime output
    unchanged. -/

example
    (pre : Pipeline Unit (Database IntBitColSchema))
    (post : Pipeline
              (Database (IntBitColSchema ⊕ [⟨"m", Int⟩])) Unit)
    (input : Unit) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd "m"
          (Expr.compose (Expr.byName "n") bitwiseNot.builtin))
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.withColumnAdd "m"
          (Expr.compose (Expr.byName "n") bitwiseNot.udf))
        Pipeline.nil +++ post) input :=
  bitwiseNot.rewriteWithColumnAdd "n" "m" pre post input

/-! Same equation under `DFOp.orderBy` (ascending sort by
    `bitwiseNot(n)`). -/

example
    (pre : Pipeline Unit (Database IntBitColSchema))
    (post : Pipeline (Database IntBitColSchema) Unit)
    (input : Unit) :
    runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName "n") bitwiseNot.builtin) true])
        Pipeline.nil +++ post) input
      = runPipeline (pre +++ Pipeline.consOp
        (DFOp.orderBy [SortKey.byExpr
          (Expr.compose (Expr.byName "n") bitwiseNot.udf) true])
        Pipeline.nil +++ post) input :=
  bitwiseNot.rewriteOrderBy "n" true pre post input

/-! ## Card: `(filterCardLeInput …).replace`

  Appending an `age > 20` filter to any prefix pipeline cannot
  increase the output row count, for any prefix producing a
  `Database PersonSchema`. The bundle's `op` / `outCard` / `rel`
  projections are definitionally the literal suffix, the flat
  `DataKind.size`, and `outputCard ≤ inputCard`, so the statement can
  be written with the underlying terms directly. -/

example
    (pre : Pipeline Unit (Database PersonSchema))
    (input : Unit) :
    (DataKind.flat PersonSchema).size
        (runPipeline (pre +++ Pipeline.consOp
          (DFOp.filter (.gt (Expr.byName "age") (.lit 20)))
          Pipeline.nil) input)
      ≤ (DataKind.flat PersonSchema).size (runPipeline pre input) :=
  (filterCardLeInput (.gt (Expr.byName "age") (.lit 20))).replace
    pre input

end LeanDBProof
