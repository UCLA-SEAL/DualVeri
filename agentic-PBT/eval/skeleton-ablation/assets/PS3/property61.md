# P61 — SkewnessNullIffPartitionSkewnessesEmpty

**statement**: In any Spark workload on arbitrary data, the global `skewness(val)` is NULL if and only if the array of per-key `skewness(val)` results, after removing nulls via array_compact, has size 0 — i.e. the global skewness is defined exactly when at least one key group's skewness is defined.

**notes**: Returns a floating-point result for the global side; the per-key recombination checks array size (integer) after compacting nulls from `collect_list`. `array_compact` drops null entries; size 0 means no key group produced a defined skewness.
