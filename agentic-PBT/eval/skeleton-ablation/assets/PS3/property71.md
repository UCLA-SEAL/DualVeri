# P71 — ArrayAggDistinctSortedFlattenEqualsGlobalDistinctSorted

**statement**: `sort_array(array_distinct(flatten(collect_list(partition_array_agg))))` equals `sort_array(array_distinct(array_agg(val)))` globally, because the set of distinct values (including nulls) collected by `array_agg` is the same whether aggregated globally or per-key then flattened, and sorting provides a canonical order for comparison.

**notes**: Exact integer, no floating-point tolerance needed (epsilon = 0 per catalog). val_types = int; `array_distinct` followed by `sort_array` (ascending) produces a canonical sorted list of distinct elements. The comparison is between two sorted integer arrays. `sort_array` in Spark (ascending) places nulls first by default. If the input is empty, both sides are empty arrays — vacuously satisfied.
