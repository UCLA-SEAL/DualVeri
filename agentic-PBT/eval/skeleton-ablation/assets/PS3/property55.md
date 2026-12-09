# P55 — TrySumNonNegativeGlobalDefinedImpliesPartitionsDefined

**statement**: For non-negative integer values, if the global `try_sum(val)` is defined (non-null), then every per-key `try_sum(val)` must also be defined (non-null), because a defined global try_sum over non-negative integers implies no partial sub-sum overflowed, so all per-key sub-sums are defined.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). Spark `try_sum` returns null on overflow. For non-negative data, overflow can only occur at or above the global sum level; if the global sum is defined, each per-key sum (being smaller or equal) is also defined. The check is: `array_size(array_compact(partition_try_sums)) == array_size(partition_try_sums)`, i.e., all per-key results are non-null. If the global result is null, vacuously satisfied.
