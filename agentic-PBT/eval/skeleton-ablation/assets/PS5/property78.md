# P78 — WithWatermarkRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.withWatermark(eventTime, delay)` to the pipeline yields an output bag identical to the input bag — watermark annotation applies only to streaming metadata and does not alter row values or multiplicities for a collectable batch DataFrame.

**notes**: Requires Spark ≥ 2.1.
