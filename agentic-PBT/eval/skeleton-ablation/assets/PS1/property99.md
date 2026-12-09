# P99 — ForallNonZeroNullsAllowedVsNoCoalescedZero

**statement**: In any Spark workload on arbitrary data, replacing `forall(coalesce(arr, array()), x -> x is null or x != 0)` with `not array_contains(transform(coalesce(arr, array()), x -> coalesce(x, 1)), 0)` yields identical results, because both characterise arrays with no zero-valued elements (treating null elements as non-zero), and a NULL `arr` is normalised to an empty array on both sides before evaluation.

**notes**: Both expressions coalesce the array input itself (not just an intermediate result) to an empty array when `arr` is NULL, so a NULL array yields `true` on both sides. Requires Spark ≥ 3.1.
