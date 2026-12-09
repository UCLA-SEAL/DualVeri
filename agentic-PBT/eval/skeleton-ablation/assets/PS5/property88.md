# P88 — GroupByCountIfMatchesInputTrueMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).agg(F.count_if(condition))` to the pipeline yields one output row per distinct key value, where the count field equals the number of input rows in that group for which the condition evaluates to true.

**notes**: Null condition values are treated as false. Requires Spark ≥ 3.5.
