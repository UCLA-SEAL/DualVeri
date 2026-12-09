class GlobalAggMinMatchesInputMinimum(OperatorSpec):
    op_name = "global_agg_min"
    is_binary = False
    min_version = "2.0"

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random
        self._start_offset = random.randrange(1 << 30)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _start_offset = getattr(self, "_start_offset", 0)
        return [
            "def _run_p52():",
            *indented,
            f"    _df = {sink}",
            "    _orderable_type_names = {",
            "        'byte', 'short', 'integer', 'long',",
            "        'float', 'double', 'decimal',",
            "        'string', 'char', 'varchar',",
            "        'date', 'timestamp', 'timestamp_ntz',",
            "        'boolean'",
            "    }",
            "    _candidates = []",
            "    for _field in _df.schema.fields:",
            "        _tn = _field.dataType.typeName()",
            "        if _tn in _orderable_type_names:",
            "            _qname = '`' + _field.name.replace('`', '``') + '`'",
            "            _candidates.append((_field.name, F.col(_qname)))",
            "    if _candidates:",
            f"        _min_col_name, _min_expr = _candidates[{_start_offset} % len(_candidates)]",
            "    else:",
            "        _min_col_name, _min_expr = '<literal 0>', F.lit(0)",
            "    _actual_rows = _df.agg(F.min(_min_expr).alias('__p52_min')).collect()",
            "    _nonnull = _df.select(_min_expr.alias('__p52_v')).where(F.col('__p52_v').isNotNull())",
            "    _expected_rows = _nonnull.orderBy(F.col('__p52_v').asc()).limit(1).collect()",
            "    _expected = _expected_rows[0][0] if _expected_rows else None",
            "    return _actual_rows, _expected, _min_col_name",
            "",
            "_actual_rows, _expected, _min_col_name = _run_p52()",
            "assert len(_actual_rows) == 1, (",
            "    f'global agg min listing violated for {_min_col_name!r}: '",
            "    f'expected exactly one output row, got {len(_actual_rows)}'",
            ")",
            "_actual = _actual_rows[0][0]",
            "try:",
            "    _equal = (_actual == _expected)",
            "except Exception:",
            "    _equal = False",
            "try:",
            "    _both_nan = (_actual != _actual) and (_expected != _expected)",
            "except Exception:",
            "    _both_nan = False",
            "assert _equal or _both_nan, (",
            "    f'global agg min listing violated for {_min_col_name!r}: '",
            "    f'actual min={_actual!r}, expected smallest non-null={_expected!r}'",
            ")",
        ]