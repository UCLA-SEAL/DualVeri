class GlobalAggKurtosisMatchesInputKurtosis(OperatorSpec):
    op_name = "kurtosis"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory
        last_err = None
        for tys in (["double"], ["float"], ["long"], ["int"], ["numeric"]):
            try:
                expr = ExprFactory(tys).get_expr(ctx=ctx, from_tables=[sink_name])
                self._col = f"({expr.emit_code()}).cast('double')"
                return self
            except Exception as e:
                last_err = e
        self._col = "F.lit(None).cast('double')"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p99_col = {self._col}",
            "",
            "def _run_p99():",
            *indented,
            f"    _p99_df = {sink}.select(_p99_col.alias('_p99_v')).cache()",
            "    try:",
            "        _p99_rows = _p99_df.collect()",
            "        _p99_agg = _p99_df.agg(F.kurtosis(F.col('_p99_v')).alias('_p99_k')).collect()",
            "    finally:",
            "        _p99_df.unpersist()",
            "    return _p99_rows, _p99_agg",
            "",
            "import math",
            "",
            "def _p99_expected_kurtosis(_vals):",
            "    _n = len(_vals)",
            "    if _n == 0:",
            "        return None",
            "    _mean = sum(_vals) / float(_n)",
            "    _m2 = 0.0",
            "    _m4 = 0.0",
            "    for _x in _vals:",
            "        _d = float(_x) - _mean",
            "        _d2 = _d * _d",
            "        _m2 += _d2",
            "        _m4 += _d2 * _d2",
            "    if _m2 == 0.0:",
            "        return float('nan')",
            "    return float(_n) * _m4 / (_m2 * _m2) - 3.0",
            "",
            "def _p99_same_double(_a, _b):",
            "    if _a is None or _b is None:",
            "        return _a is None and _b is None",
            "    _a = float(_a)",
            "    _b = float(_b)",
            "    if math.isnan(_a) or math.isnan(_b):",
            "        return math.isnan(_a) and math.isnan(_b)",
            "    if math.isinf(_a) or math.isinf(_b):",
            "        return _a == _b",
            "    return math.isclose(_a, _b, rel_tol=1e-7, abs_tol=1e-9)",
            "",
            "_p99_rows, _p99_agg = _run_p99()",
            "assert len(_p99_agg) == 1, f'kurtosis global agg violated: expected one row, got {len(_p99_agg)}'",
            "_p99_vals = [r[0] for r in _p99_rows if r[0] is not None]",
            "_p99_actual = _p99_agg[0][0]",
            "_p99_expected = _p99_expected_kurtosis(_p99_vals)",
            "assert _p99_same_double(_p99_actual, _p99_expected), (",
            "    f'kurtosis global agg violated: actual={_p99_actual!r}, '",
            "    f'expected={_p99_expected!r}, n_non_null={len(_p99_vals)}')",
        ]