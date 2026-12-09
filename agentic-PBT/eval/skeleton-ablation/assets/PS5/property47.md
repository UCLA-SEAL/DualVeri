# P47 — SampleByFixedSeedOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending `.sampleBy(col, fractions, seed)` with a fixed random seed to the pipeline yields an output bag that is a deterministic submultiset of the input bag — stratified sampling without replacement can only remove occurrences and never adds new rows.

**notes**: Fixed seed makes the result deterministic. Requires Spark ≥ 2.0.
