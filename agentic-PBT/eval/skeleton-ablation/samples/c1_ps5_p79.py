class SortRowsEqual(OperatorSpec):
    op_name = "sort"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._sort_expr = "F.lit(0).asc()"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_sort_col = {self._sort_expr}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.sort(_sort_col).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), ("
            "f'sort listing violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'sort listing violated: {_msg}'",
        ]