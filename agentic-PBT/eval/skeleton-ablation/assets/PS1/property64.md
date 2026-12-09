# P64 — ExistsMirrorEqualZipWithReverseSwap

**statement**: In any Spark workload on arbitrary data, replacing `exists(zip_with(arr, reverse(arr), (x, y) -> x <=> y), z -> z)` with `exists(zip_with(reverse(arr), arr, (x, y) -> x <=> y), z -> z)` yields identical results, because null-safe equality is symmetric and swapping operands does not change which mirror pairs match.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
