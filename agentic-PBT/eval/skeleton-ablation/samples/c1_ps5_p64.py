class GroupByCollectSetMatchesInputDistinctValues(OperatorSpec):
    op_name = "groupBy.collect_set"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        try:
            from generator.expr.factory import ExprFactory
            self._key_expr = ExprFactory(["bool"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
        except Exception:
            self._key_expr = "F.lit(True)"

        try:
            from generator.expr.factory import ExprFactory
            self._val_expr = ExprFactory(["bool"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
        except Exception:
            self._val_expr = "F.lit(True)"

        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p64_key_expr = {self._key_expr}",
            f"_p64_val_expr = {self._val_expr}",
            "",
            "def _p64_canon(_x):",
            "    if isinstance(_x, float) and _x != _x:",
            "        return ('__p64_nan__',)",
            "    if isinstance(_x, bytearray):",
            "        return bytes(_x)",
            "    if hasattr(_x, 'asDict'):",
            "        _d = _x.asDict(recursive=False)",
            "        return ('row', tuple((_k, _p64_canon(_v)) for _k, _v in _d.items()))",
            "    if isinstance(_x, list):",
            "        return ('list', tuple(_p64_canon(_v) for _v in _x))",
            "    if isinstance(_x, tuple):",
            "        return ('tuple', tuple(_p64_canon(_v) for _v in _x))",
            "    if isinstance(_x, dict):",
            "        _items = [(_p64_canon(_k), _p64_canon(_v)) for _k, _v in _x.items()]",
            "        return ('dict', tuple(sorted(_items, key=lambda _kv: repr(_kv[0]))))",
            "    return _x",
            "",
            "def _run_p64():",
            *indented,
            f"    _base = {sink}.select(",
            "        _p64_key_expr.alias('__p64_key'),",
            "        _p64_val_expr.alias('__p64_val')",
            "    ).cache()",
            "    try:",
            "        _q = _base.collect()",
            "        _r = _base.groupBy(F.col('__p64_key')).agg(",
            "            F.collect_set(F.col('__p64_val')).alias('__p64_set')",
            "        ).collect()",
            "        return _q, _r",
            "    finally:",
            "        _base.unpersist()",
            "",
            "_q_rows, _r_rows = _run_p64()",
            "_expected = {}",
            "for _row in _q_rows:",
            "    _k = _p64_canon(_row['__p64_key'])",
            "    _expected.setdefault(_k, set())",
            "    _v = _row['__p64_val']",
            "    if _v is not None:",
            "        _expected[_k].add(_p64_canon(_v))",
            "",
            "_expected_keys = set(_expected.keys())",
            "assert len(_r_rows) == len(_expected_keys), (",
            "    f'groupBy.collect_set listing violated: output row count {len(_r_rows)} '",
            "    f'!= distinct key count {len(_expected_keys)}'",
            ")",
            "",
            "_seen_keys = set()",
            "for _row in _r_rows:",
            "    _k = _p64_canon(_row['__p64_key'])",
            "    assert _k not in _seen_keys, f'groupBy.collect_set listing violated: duplicate output key {_k!r}'",
            "    _seen_keys.add(_k)",
            "    assert _k in _expected, f'groupBy.collect_set listing violated: unexpected output key {_k!r}'",
            "    _vals = _row['__p64_set']",
            "    assert _vals is not None, f'groupBy.collect_set listing violated: null set for key {_k!r}'",
            "    _got_list = [_p64_canon(_v) for _v in _vals]",
            "    assert len(_got_list) == len(set(_got_list)), (",
            "        f'groupBy.collect_set listing violated: duplicate set elements for key {_k!r}: {_got_list!r}'",
            "    )",
            "    _got = set(_got_list)",
            "    assert _got == _expected[_k], (",
            "        f'groupBy.collect_set listing violated for key={_k!r}: got {_got!r}, expected {_expected[_k]!r}'",
            "    )",
            "",
            "assert _seen_keys == _expected_keys, (",
            "    f'groupBy.collect_set listing violated: seen keys {_seen_keys!r} != expected keys {_expected_keys!r}'",
            ")",
        ]