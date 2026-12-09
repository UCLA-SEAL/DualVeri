# P28 — VarSampDefinedIfAnyPartitionVarSampDefined

**statement**: If any per-key `var_samp(val)` is defined (non-null), then the global `var_samp(val)` must also be defined (non-null), because the existence of a key group with at least two non-null values guarantees the global aggregation over the same rows also has at least two non-null values.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if numeric comparison is needed, but this is a definedness-only check. Spark `var_samp` returns null when there are fewer than two non-null values. The recombination uses `array_size(array_compact(partition var_samp results))`; the property holds when that count is positive and the global result is non-null. Exact integer, no floating-point tolerance needed for the definedness check.
