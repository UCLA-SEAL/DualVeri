# P20 — CountNegativeConditionalAggregateVsFilterAggregate

**statement**: In any Spark workload on arbitrary data, replacing `aggregate(arr, 0, (acc, x) -> acc + (if x is not null and x < 0 then 1 else 0))` with `size(filter(arr, x -> x is not null and x < 0))` yields identical results, because conditional accumulation and filter-then-size both count exactly the non-null negative elements.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
