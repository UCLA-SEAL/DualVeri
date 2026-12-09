class GroupByCollectListMatchesInputValues(OperatorSpec):
    op_name = "groupBy.collect_list"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory

        key_expr = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        val_expr = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])

        self._key = key_expr.emit_code()
        self._val = f"F.coalesce(({val_expr.emit_code()}), F.lit(False))"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p61_key = {self._key}",
            f"_p61_val = {self._val}",
            "",
            "def _p61_canon(x):",
            "    if x is None:",
            "        return ('__null__',)",
            "    if isinstance(x, float):",
            "        if x != x:",
            "            return ('__nan__',)",
            "        return ('float', x)",
            "    if isinstance(x, bytearray):",
            "        return ('bytes', bytes(x))",
            "    if isinstance(x, (list, tuple)):",
            "        return ('seq', tuple(_p61_canon(v) for v in x))",
            "    if isinstance(x, dict):",
            "        return ('dict', tuple(sorted((_p61_canon(k), _p61_canon(v)) for k, v in x.items())))",
            "    if hasattr(x, 'asDict'):",
            "        d = x.asDict(recursive=False)",
            "        return ('row', tuple((k, _p61_canon(v)) for k, v in sorted(d.items())))",
            "    return (type(x).__name__, x)",
            "",
            "def _p61_inc(mm, k, v):",
            "    bucket = mm.setdefault(k, {})",
            "    bucket[v] = bucket.get(v, 0) + 1",
            "",
            "def _run_p61():",
            *indented,
            f"    _base = {sink}.select(_p61_key.alias('__p61_key'), _p61_val.alias('__p61_val')).cache()",
            "    try:",
            "        _base.count()",
            "        _input_rows = _base.collect()",
            "        _actual_rows = (",
            "            _base.groupBy(F.col('__p61_key'))",
            "                 .agg(F.collect_list(F.col('__p61_val')).alias('__p61_vals'))",
            "                 .collect()",
            "        )",
            "        return _input_rows, _actual_rows",
            "    finally:",
            "        _base.unpersist()",
            "",
            "_input_rows, _actual_rows = _run_p61()",
            "",
            "_expected = {}",
            "for _row in _input_rows:",
            "    _k = _p61_canon(_row['__p61_key'])",
            "    _v = _p61_canon(_row['__p61_val'])",
            "    _p61_inc(_expected, _k, _v)",
            "",
            "_actual = {}",
            "_seen_keys = set()",
            "for _row in _actual_rows:",
            "    _k = _p61_canon(_row['__p61_key'])",
            "    assert _k not in _seen_keys, 'groupBy.collect_list listing violated: duplicate output row for a key'",
            "    _seen_keys.add(_k)",
            "    _vals = _row['__p61_vals']",
            "    assert _vals is not None, 'groupBy.collect_list listing violated: collected list is null'",
            "    for _v_raw in _vals:",
            "        _p61_inc(_actual, _k, _p61_canon(_v_raw))",
            "",
            "assert len(_actual_rows) == len(_expected), (",
            "    f'groupBy.collect_list listing violated: expected {len(_expected)} key rows, got {len(_actual_rows)}'",
            ")",
            "assert set(_actual.keys()) == set(_expected.keys()), (",
            "    f'groupBy.collect_list listing violated: key set mismatch; expected {set(_expected.keys())}, got {set(_actual.keys())}'",
            ")",
            "assert _actual == _expected, (",
            "    f'groupBy.collect_list listing violated: collected values differ; expected {_expected}, got {_actual}'",
            ")",
        ]