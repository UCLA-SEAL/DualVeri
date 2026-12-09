# P98 — ArrayAggCompactSortedDistinctMaxFlattenEqualsGlobalCompactSortedDistinctMax

**statement**: `array_max(array_distinct(sort_array(array_compact(flatten(collect_list(partition_array_agg))))))` equals the same expression on the global `array_agg(val)`, because null removal, sorting, deduplication, and maximum extraction together yield a canonical scalar that is invariant under partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6. val_types = int; the pipeline is: flatten → compact (remove nulls) → sort_array → array_distinct → array_max. The maximum of the distinct non-null sorted values equals the maximum non-null value overall. If all inputs are null, both sides are null — vacuously satisfied.
