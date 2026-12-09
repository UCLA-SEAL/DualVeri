# P21 — GroupByCountMatchesInputMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending `.groupBy(key).count()` to the pipeline yields one output row per distinct key value, where the `count` field equals the number of times that key value appears in the input bag.

**notes**: Requires Spark ≥ 2.0.
