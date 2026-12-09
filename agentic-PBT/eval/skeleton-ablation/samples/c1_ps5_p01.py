class FilterOutputSubset(OperatorSpec):
    op_name = "filter"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory
        pred = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        self._pred = pred.emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_pred = {self._pred}",
            "",
            "def _run_pair():",
            *indented,
            f"    _base = {sink}.cache()",
            "    try:",
            "        _q = _base.collect()",
            "        _r = _base.filter(_pred).collect()",
            "        return _q, _r",
            "    finally:",
            "        _base.unpersist()",
            "",
            "from pbt.util import compare_subset_collected",
            "_q, _r = _run_pair()",
            "assert len(_r) <= len(_q), (",
            "    f'filter listing violated: count {len(_r)} > {len(_q)}')",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'filter listing violated: {_msg}'",
        ]