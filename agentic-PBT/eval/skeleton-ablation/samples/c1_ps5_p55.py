class GlobalAggStddevMatchesInputSampleStddev(OperatorSpec):
    op_name = "global_agg_stddev"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._expr = None
        try:
            from generator.expr.factory import ExprFactory
            expr = ExprFactory(["numeric"]).get_expr(ctx=ctx, from_tables=[sink_name])
            self._expr = expr.emit_code()
        except Exception:
            self._expr = None
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        expr_code = getattr(self, "_expr", None)
        return [
            f"_p55_expr = {expr_code}" if expr_code is not None else "_p55_expr = None",
            "",
            "def _p55_values_df():",
            *indented,
            "    if _p55_expr is None:",
            "        _p55_num_cols = []",
            f"        for _p55_f in {sink}.schema.fields:",
            "            if isinstance(_p55_f.dataType, (ByteType, ShortType, IntegerType, LongType, FloatType, DoubleType, DecimalType)):",
            "                _p55_num_cols.append(_p55_f.name)",
            "        if _p55_num_cols:",
            "            _p55_name = _p55_num_cols[0].replace('`', '``')",
            "            _p55_col_expr = F.col(f'`{_p55_name}`')",
            "        else:",
            "            _p55_col_expr = F.lit(0.0)",
            "    else:",
            "        _p55_col_expr = _p55_expr",
            f"    return {sink}.select(_p55_col_expr.cast('double').alias('_p55_v')).cache()",
            "",
            "import math",
            "_p55_df = _p55_values_df()",
            "try:",
            "    _p55_rows = _p55_df.collect()",
            "    _p55_agg_rows = _p55_df.agg(F.stddev(F.col('_p55_v')).alias('_p55_stddev')).collect()",
            "finally:",
            "    _p55_df.unpersist()",
            "",
            "assert len(_p55_agg_rows) == 1, (",
            "    f'global stddev aggregation violated: expected one row, got {len(_p55_agg_rows)}')",
            "",
            "_p55_vals = []",
            "for _p55_row in _p55_rows:",
            "    _p55_val = _p55_row['_p55_v']",
            "    if _p55_val is not None:",
            "        _p55_vals.append(float(_p55_val))",
            "",
            "_p55_actual = _p55_agg_rows[0]['_p55_stddev']",
            "if len(_p55_vals) < 2:",
            "    assert _p55_actual is None, (",
            "        f'global stddev aggregation violated: expected null for n={len(_p55_vals)}, got {_p55_actual!r}')",
            "else:",
            "    _p55_n = len(_p55_vals)",
            "    _p55_mean = sum(_p55_vals) / _p55_n",
            "    _p55_ss = 0.0",
            "    for _p55_x in _p55_vals:",
            "        _p55_d = _p55_x - _p55_mean",
            "        _p55_ss += _p55_d * _p55_d",
            "    _p55_expected = math.sqrt(_p55_ss / (_p55_n - 1))",
            "    assert _p55_actual is not None, (",
            "        f'global stddev aggregation violated: expected {_p55_expected!r} for n={_p55_n}, got null')",
            "    _p55_actual_f = float(_p55_actual)",
            "    if math.isnan(_p55_expected):",
            "        assert math.isnan(_p55_actual_f), (",
            "            f'global stddev aggregation violated: expected NaN for n={_p55_n}, got {_p55_actual_f!r}')",
            "    elif math.isinf(_p55_expected):",
            "        assert math.isinf(_p55_actual_f) and ((_p55_actual_f > 0) == (_p55_expected > 0)), (",
            "            f'global stddev aggregation violated: expected {_p55_expected!r} for n={_p55_n}, got {_p55_actual_f!r}')",
            "    else:",
            "        assert math.isclose(_p55_actual_f, _p55_expected, rel_tol=1e-7, abs_tol=1e-7), (",
            "            f'global stddev aggregation violated: expected {_p55_expected!r} for n={_p55_n}, got {_p55_actual_f!r}')",
        ]