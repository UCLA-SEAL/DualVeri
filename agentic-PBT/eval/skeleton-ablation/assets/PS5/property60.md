# P60 — WithColumnsRenamedRowsEqual

**statement**: For any upstream Spark workload on arbitrary data, appending `.withColumnsRenamed({old: new, ...})` to the pipeline yields an output bag identical to the input bag — bulk column renaming changes only schema labels and does not alter row values or multiplicities.

**notes**: Requires Spark ≥ 3.4.
