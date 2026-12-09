class OrderByRowsEqual(OperatorSpec):
    op_name = "orderBy"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._order_exprs = ["F.lit(0)"]
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_order_exprs = [{', '.join(self._order_exprs)}]",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.orderBy(*_order_exprs).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'orderBy listing violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'orderBy listing violated: {_msg}'",
        ]