class SortWithinPartitionsRowsEqual(OperatorSpec):
    op_name = "sortWithinPartitions"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._sort_cols = ["F.lit(0)"]
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_sort_cols = [{', '.join(self._sort_cols)}]",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.sortWithinPartitions(*_sort_cols).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'sortWithinPartitions rows-equal violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'sortWithinPartitions rows-equal violated: {_msg}'",
        ]