class GlobalAggAvgMatchesInputMean(OperatorSpec):
    op_name = "global_agg_avg"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory

        for _types in (["numeric"], ["int"], ["float"], ["double"]):
            try:
                self._col = ExprFactory(_types).get_expr(
                    ctx=ctx, from_tables=[sink_name]
                ).emit_code()
                break
            except Exception:
                self._col = None

        if self._col is None:
            self._col = "F.lit(0)"

        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "import math",
            f"_p54_avg_col = ({self._col}).cast('double')",
            "",
            "def _run_p54():",
            *indented,
            f"    _p54_df = {sink}.select(_p54_avg_col.alias('__p54_v')).cache()",
            "    try:",
            "        _p54_input_rows = _p54_df.collect()",
            "        _p54_agg_rows = _p54_df.agg(F.avg(F.col('__p54_v')).alias('__p54_avg')).collect()",
            "        return _p54_input_rows, _p54_agg_rows",
            "    finally:",
            "        _p54_df.unpersist()",
            "",
            "_p54_input_rows, _p54_agg_rows = _run_p54()",
            "assert len(_p54_agg_rows) == 1, f'global agg avg listing violated: expected 1 output row, got {len(_p54_agg_rows)}'",
            "_p54_actual = _p54_agg_rows[0][0]",
            "_p54_vals = [_p54_row[0] for _p54_row in _p54_input_rows if _p54_row[0] is not None]",
            "",
            "if not _p54_vals:",
            "    _p54_expected = None",
            "else:",
            "    _p54_has_nan = any(math.isnan(float(_p54_v)) for _p54_v in _p54_vals)",
            "    _p54_has_inf = any(math.isinf(float(_p54_v)) for _p54_v in _p54_vals)",
            "    if _p54_has_nan:",
            "        _p54_expected = float('nan')",
            "    elif _p54_has_inf:",
            "        _p54_expected = sum(float(_p54_v) for _p54_v in _p54_vals) / float(len(_p54_vals))",
            "    else:",
            "        _p54_expected = math.fsum(float(_p54_v) for _p54_v in _p54_vals) / float(len(_p54_vals))",
            "",
            "if _p54_expected is None:",
            "    assert _p54_actual is None, f'global agg avg listing violated: expected null for empty/all-null input, got {_p54_actual!r}'",
            "else:",
            "    assert _p54_actual is not None, f'global agg avg listing violated: expected {_p54_expected!r}, got null'",
            "    if math.isnan(_p54_expected):",
            "        assert isinstance(_p54_actual, float) and math.isnan(_p54_actual), f'global agg avg listing violated: expected NaN, got {_p54_actual!r}'",
            "    elif math.isinf(_p54_expected):",
            "        assert float(_p54_actual) == _p54_expected, f'global agg avg listing violated: expected {_p54_expected!r}, got {_p54_actual!r}'",
            "    else:",
            "        assert math.isfinite(float(_p54_actual)), f'global agg avg listing violated: expected finite {_p54_expected!r}, got {_p54_actual!r}'",
            "        _p54_tol = 1e-6 * max(1.0, abs(float(_p54_expected)), abs(float(_p54_actual)))",
            "        assert abs(float(_p54_actual) - float(_p54_expected)) <= _p54_tol, f'global agg avg listing violated: expected {_p54_expected!r}, got {_p54_actual!r}, tol {_p54_tol!r}'",
        ]