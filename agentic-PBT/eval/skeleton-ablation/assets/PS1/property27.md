# P27 — CountNullFilterVsAggregate

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x is null))` with `aggregate(arr, 0, (acc, x) -> acc + (if x is null then 1 else 0))` yields identical results, because both count exactly one per null element.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
