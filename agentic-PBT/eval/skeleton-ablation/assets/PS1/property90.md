# P90 — CountNullOrNegativeFilterVsAggregate

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x is null or (x is not null and x < 0)))` with `aggregate(arr, 0, (acc, x) -> acc + (if x is null or x < 0 then 1 else 0))` yields identical results, because both count elements that are null or negative.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
