# P58 — ExistsNullVsArrayExceptNonNullFilter

**statement**: In any Spark workload on arbitrary data, replacing `exists(arr, x -> x is null)` with `size(array_except(arr, filter(arr, x -> x is not null))) > 0` yields identical results, because subtracting all non-null elements leaves exactly the null elements, whose presence is then checked.

**notes**: Both expressions handle null elements consistently; null normalisation (coalesce / null-safe predicates) is applied symmetrically on both sides as described in the statement. Requires Spark ≥ 3.1.
