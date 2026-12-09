# P90 — ArrayAggCompactShuffleSizeFlattenEqualsGlobalCompactShuffleSize

**statement**: `array_size(shuffle(array_compact(flatten(collect_list(partition_array_agg)))))` equals `array_size(shuffle(array_compact(array_agg(val))))` globally, because null removal preserves the non-null element count, and shuffle does not change size; the count is invariant under partitioned aggregation and flattening.

**notes**: Returns a floating-point result; use tolerance ε_abs = ε_rel = 1e-6 if needed, but this is an integer size check. val_types = int; `array_compact` removes nulls, `shuffle` permutes, `array_size` extracts size. The non-null count is the same globally as in the flattened per-key multiset. If all inputs are null, both sides are 0 — vacuously satisfied.
