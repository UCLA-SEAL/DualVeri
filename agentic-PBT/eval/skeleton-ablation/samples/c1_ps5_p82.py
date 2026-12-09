class GlobalAggMedianMatchesInputMedian(OperatorSpec):
    op_name = "agg(median)"
    min_version = "3.4"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        _rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)
        if _rng is not None and hasattr(_rng, "randrange"):
            self._offset = _rng.randrange(1000003)
        else:
            import random
            self._offset = random.randrange(1000003)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _offset = getattr(self, "_offset", 0)
        return [
            "def _p82_quote_col(_name):",
            "    return '`' + _name.replace('`', '``') + '`'",
            "",
            "def _p82_renamed_df(_df):",
            "    return _df.toDF(*['__p82_c%d' % _i for _i in range(len(_df.columns))])",
            "",
            "def _p82_value_expr(_df):",
            "    _candidates = []",
            "    for _field in _df.schema.fields:",
            "        _dt = _field.dataType",
            "        if isinstance(_dt, (ByteType, ShortType, IntegerType, LongType, FloatType, DoubleType, DecimalType, NullType)):",
            "            _candidates.append((_field.name, _dt))",
            "    if not _candidates:",
            "        return F.lit(0.0).cast('double')",
            f"    _name, _dt = _candidates[{_offset} % len(_candidates)]",
            "    _qname = _p82_quote_col(_name)",
            "    _base = F.col(_qname).cast('double')",
            "    if isinstance(_dt, (FloatType, DoubleType)):",
            "        _raw = F.col(_qname)",
            "        return F.when(F.isnan(_raw) | (_raw == F.lit(float('inf'))) | (_raw == F.lit(float('-inf'))), F.lit(None).cast('double')).otherwise(_base)",
            "    return _base",
            "",
            "def _run_p82():",
            *indented,
            f"    _df = _p82_renamed_df({sink})",
            "    _vals_df = _df.select(_p82_value_expr(_df).alias('__v')).cache()",
            "    try:",
            "        _q = _vals_df.collect()",
            "        _r = _vals_df.agg(F.median(F.col('__v')).alias('__median')).collect()",
            "        return _q, _r",
            "    finally:",
            "        _vals_df.unpersist()",
            "",
            "_q, _r = _run_p82()",
            "assert len(_r) == 1, f'agg(median) violated: expected one output row, got {len(_r)}'",
            "_vals = [_row[0] for _row in _q if _row[0] is not None]",
            "if not _vals:",
            "    _expected = None",
            "else:",
            "    _vals = sorted(_vals)",
            "    _n = len(_vals)",
            "    if _n % 2:",
            "        _expected = _vals[_n // 2]",
            "    else:",
            "        _expected = (_vals[_n // 2 - 1] + _vals[_n // 2]) / 2.0",
            "_actual = _r[0][0]",
            "if _expected is None:",
            "    assert _actual is None, f'agg(median) violated: expected null median for empty/all-null input, got {_actual!r}'",
            "else:",
            "    assert _actual is not None, f'agg(median) violated: expected median {_expected!r}, got null'",
            "    _af = float(_actual)",
            "    _ef = float(_expected)",
            "    if _af != _ef:",
            "        assert _af == _af and _ef == _ef, f'agg(median) violated: expected {_ef!r}, got {_af!r}'",
            "        assert _af not in (float('inf'), float('-inf')) and _ef not in (float('inf'), float('-inf')), f'agg(median) violated: expected {_ef!r}, got {_af!r}'",
            "        _tol = 1e-9 * max(1.0, abs(_ef))",
            "        assert abs(_af - _ef) <= _tol, f'agg(median) violated: expected {_expected!r}, got {_actual!r}; collected non-null values={_vals!r}'",
        ]