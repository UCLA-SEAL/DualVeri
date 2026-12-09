class GlobalAggCountIfMatchesInputTrueMultiplicity(OperatorSpec):
    op_name = "agg_count_if"
    min_version = "3.5"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory
        pred = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        self._pred = pred.emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_cond = {self._pred}",
            "",
            "def _run_base():",
            *indented,
            f"    return {sink}",
            "",
            "_base = _run_base().cache()",
            "try:",
            "    _base.count()",
            "    _vals = _base.select(_cond.alias('_p87_pred')).collect()",
            "    _out = _base.agg(F.count_if(_cond).alias('_p87_count')).collect()",
            "finally:",
            "    _base.unpersist()",
            "",
            "assert len(_out) == 1, (",
            "    f'agg_count_if listing violated: expected one output row, got {len(_out)}'",
            ")",
            "_expected = sum(1 for _row in _vals if _row[0] is True)",
            "_actual = _out[0]['_p87_count']",
            "assert _actual == _expected, (",
            "    f'agg_count_if listing violated: expected {_expected}, got {_actual}'",
            ")",
        ]