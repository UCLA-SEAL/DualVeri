# P31 — TrySumNonNegativeProjectionDefinedGeqPartitionMax

**statement**: For non-negative integer values, when the global `try_sum(val)` is defined (non-null), it is ≥ the maximum per-key `try_sum(val)`, because the global sum over non-negative values dominates any partial sum over a subset.

**notes**: Exact integer, no floating-point tolerance needed. Spark `try_sum` behaves like `sum` but returns null on overflow instead of raising an error. The non-negative projection means only non-null non-negative values are used. If the global `try_sum` is null (overflow occurred), the property is not applicable — the test only fires when the global result is defined. If all values are null, both sides are null — vacuously satisfied.
