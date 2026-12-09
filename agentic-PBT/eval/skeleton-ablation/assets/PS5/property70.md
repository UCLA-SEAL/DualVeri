# P70 — DescribeCountMatchesInputNonNullMultiplicity

**statement**: For any upstream Spark workload on arbitrary data, appending `.describe()` to the pipeline yields an output that includes a 'count' row whose string-encoded values equal the non-null count of each applicable column (numeric and string) across the entire input bag.

**notes**: Output values are strings; 'count' is one of the five summary rows. Requires Spark ≥ 1.3.
