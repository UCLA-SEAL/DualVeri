# P87 — GlobalAggCountIfMatchesInputTrueMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending a global `.agg(F.count_if(condition))` to the pipeline yields a single output row whose value equals the number of input rows for which the boolean condition evaluates to true.

**notes**: Null condition values are treated as false and excluded from the count. Requires Spark ≥ 3.5.
