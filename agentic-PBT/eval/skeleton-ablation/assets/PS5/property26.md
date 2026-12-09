# P26 — SampleWithoutReplacementOutputSubset

**statement**: For any upstream Spark workload on arbitrary data, appending `.sample(fraction, seed)` (without replacement) to the pipeline yields an output bag that is a submultiset of the input bag — sampling can only remove row occurrences and never creates a row that was not in the input.

**notes**: Requires Spark ≥ 2.0.
