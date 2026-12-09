# P53 — WithColumnsAddsColumnsRowsSuperset

**statement**: For any upstream Spark workload on arbitrary data, appending `.withColumns({name: expr, ...})` to the pipeline yields an output such that projecting the output back to the original columns recovers the input bag exactly — each input row is preserved with additional or replaced columns appended.

**notes**: Requires Spark ≥ 3.3.
