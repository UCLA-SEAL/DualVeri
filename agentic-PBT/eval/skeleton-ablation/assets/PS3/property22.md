# P22 — ModeDeterministicUniformPartitionModesEqualsGlobal

**statement**: When all non-null per-key `mode(DETERMINISTIC)(val)` results are identical, the global `mode(DETERMINISTIC)(val)` must equal that unanimous value, because unanimous frequency dominance across all partitions forces the global deterministic mode to select the same value.

**notes**: Exact integer, no floating-point tolerance needed. Spark deterministic mode with `DETERMINISTIC` tie-breaking is used; the recombination computes `array_distinct(array_compact(collect_list(partition_mode)))` and checks the result has size 1. If all per-key modes are null, the property is vacuously satisfied.
