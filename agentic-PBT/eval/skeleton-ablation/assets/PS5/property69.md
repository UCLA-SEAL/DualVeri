# P69 — SummaryCountMatchesInputNonNullMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending `.summary('count')` to the pipeline yields a single output row whose string-encoded values equal the non-null count of each applicable column (numeric and string) across the entire input bag.

**notes**: Output values are strings. Requires Spark ≥ 2.3.
