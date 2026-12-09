# P78 — ArrayAggCompactSortedFlattenEqualsGlobalCompactSorted

**statement**: `sort_array(array_compact(flatten(collect_list(partition_array_agg))))` equals `sort_array(array_compact(array_agg(val)))` globally, because null removal and canonical ascending sorting commute with per-key partitioned aggregation and flattening, yielding identical sorted non-null integer arrays.

**notes**: This is an exact array equality check on sorted integer arrays; no floating-point tolerance applies. val_types = int; `array_compact` removes nulls, `sort_array` (ascending, nulls first) canonicalizes order. The comparison is between two sorted integer arrays of non-null values. If all inputs are null, both sides are empty arrays — vacuously satisfied.
