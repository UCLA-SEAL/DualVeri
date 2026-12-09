# P92 — CountOddFilterVsAggregate

**statement**: In any Spark workload on arbitrary data, replacing `size(filter(arr, x -> x is not null and x % 2 != 0))` with `aggregate(arr, 0, (acc, x) -> acc + (if x is not null and x % 2 != 0 then 1 else 0))` yields identical results, because filtering odd elements and summing an odd-indicator give the same count.

**notes**: Both expressions handle null elements consistently; the equivalence holds whenever the array column is non-null. Requires Spark ≥ 3.1.
