# P16 — ReplaceValuesRowsSubstituted

**statement**: For any upstream Spark workload on arbitrary data, appending `.replace(to_replace, value, subset)` to the pipeline yields an output where each row matches the corresponding input row except that cells whose value equals `to_replace` in the specified columns are replaced by `value` — row count is unchanged.

**notes**: Requires Spark ≥ 2.0.
