# P77 — FreqItemsValuesFromInputDomain

**statement**: For any upstream Spark workload on arbitrary data, calling `.stat.freqItems([col], support)` on the pipeline yields an output array of candidate frequent values such that every reported value was present in the input column — `freqItems` can only surface values that existed in the input, never invent new ones.

**notes**: The result is approximate; not all frequent items are guaranteed to appear, and some may be false positives. Requires Spark ≥ 2.0.
