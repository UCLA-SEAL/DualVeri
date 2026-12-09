class GlobalAggVarianceMatchesInputSampleVariance(OperatorSpec):
    op_name = "agg_variance"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        try:
            from generator.expr.factory import ExprFactory
            expr = ExprFactory(["numeric"]).get_expr(ctx=ctx, from_tables=[sink_name])
            self._col_expr = f"({expr.emit_code()}).cast('double')"
        except Exception:
            self._col_expr = "F.lit(0.0).cast('double')"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p63_col = {self._col_expr}",
            "",
            "def _run_q_values():",
            *indented,
            f"    return {sink}.select(_p63_col.alias('_p63_x')).collect()",
            "",
            "def _run_r_variance():",
            *indented,
            f"    return {sink}.agg(F.variance(_p63_col).alias('_p63_var')).collect()",
            "",
            "import math",
            "_p63_rows = _run_r_variance()",
            "assert len(_p63_rows) == 1, (",
            "    f'agg variance violated: expected exactly one output row, got {len(_p63_rows)}')",
            "_p63_actual = _p63_rows[0][0]",
            "",
            "_p63_values = []",
            "for _p63_row in _run_q_values():",
            "    _p63_v = _p63_row[0]",
            "    if _p63_v is not None:",
            "        _p63_values.append(float(_p63_v))",
            "",
            "_p63_n = len(_p63_values)",
            "if _p63_n < 2:",
            "    _p63_expected = None",
            "else:",
            "    if any((not math.isfinite(_p63_x)) for _p63_x in _p63_values):",
            "        _p63_expected = float('nan')",
            "    else:",
            "        _p63_mean = math.fsum(_p63_values) / _p63_n",
            "        _p63_ss = math.fsum(((_p63_x - _p63_mean) * (_p63_x - _p63_mean))",
            "                            for _p63_x in _p63_values)",
            "        _p63_expected = _p63_ss / (_p63_n - 1)",
            "",
            "if _p63_expected is None:",
            "    assert _p63_actual is None, (",
            "        f'agg variance violated: expected null for n={_p63_n}, got {_p63_actual!r}')",
            "else:",
            "    assert _p63_actual is not None, (",
            "        f'agg variance violated: expected {_p63_expected!r} for n={_p63_n}, got null')",
            "    _p63_actual_f = float(_p63_actual)",
            "    if math.isnan(_p63_expected):",
            "        assert math.isnan(_p63_actual_f), (",
            "            f'agg variance violated: expected NaN for n={_p63_n}, got {_p63_actual!r}')",
            "    elif math.isinf(_p63_expected):",
            "        assert math.isinf(_p63_actual_f) and ((_p63_expected > 0) == (_p63_actual_f > 0)), (",
            "            f'agg variance violated: expected {_p63_expected!r} for n={_p63_n}, got {_p63_actual!r}')",
            "    else:",
            "        assert math.isfinite(_p63_actual_f), (",
            "            f'agg variance violated: expected finite {_p63_expected!r} for n={_p63_n}, got {_p63_actual!r}')",
            "        _p63_abs_err = abs(_p63_actual_f - _p63_expected)",
            "        _p63_tol = 1e-7 * max(1.0, abs(_p63_expected), abs(_p63_actual_f))",
            "        assert _p63_abs_err <= _p63_tol, (",
            "            f'agg variance violated: expected sample variance {_p63_expected!r} for n={_p63_n}, '",
            "            f'got {_p63_actual!r}; abs_err={_p63_abs_err}, tol={_p63_tol}')",
        ]