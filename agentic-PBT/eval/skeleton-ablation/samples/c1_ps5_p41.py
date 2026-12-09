class PivotCountMatchesInputMultiplicity(OperatorSpec):
    op_name = "groupBy.pivot.count"
    min_version = "2.0"
    is_binary = False

    _key_offset = 0
    _pivot_offset = 1

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)
        if rng is not None and hasattr(rng, "randrange"):
            self._key_offset = int(rng.randrange(97))
            self._pivot_offset = int(rng.randrange(97))
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        key_offset = int(getattr(self, "_key_offset", 0))
        pivot_offset = int(getattr(self, "_pivot_offset", 1))

        return [
            "def _pbt_norm_df():",
            *indented,
            f"    _df = {sink}",
            "    _orig_fields = list(_df.schema.fields)",
            "    if _orig_fields:",
            "        _df = _df.toDF(*['__pbt_src_%d' % _i for _i in range(len(_orig_fields))])",
            "    _usable = []",
            "    for _f in _df.schema.fields:",
            "        _tn = _f.dataType.typeName()",
            "        if _tn not in ('array', 'map', 'struct', 'void', 'variant'):",
            "            _usable.append(_f.name)",
            "    if _usable:",
            f"        _key_name = _usable[{key_offset} % len(_usable)]",
            f"        _pivot_name = _usable[{pivot_offset} % len(_usable)]",
            "        _key_src = F.col(_key_name).cast('string')",
            "        _pivot_src = F.col(_pivot_name).cast('string')",
            "    else:",
            "        _key_src = F.lit('__pbt_no_usable_columns__')",
            "        _pivot_src = F.lit('__pbt_no_usable_columns__')",
            "    _key_col = F.when(_key_src.isNull(), F.lit('n:')).otherwise(F.concat(F.lit('v:'), _key_src))",
            "    _pivot_enc = F.when(_pivot_src.isNull(), F.lit('n:')).otherwise(F.concat(F.lit('v:'), _pivot_src))",
            "    _pivot_col = F.concat(F.lit('b:'), F.pmod(F.xxhash64(_pivot_enc), F.lit(7)).cast('string'))",
            "    return _df.select(_key_col.alias('__pbt_key'), _pivot_col.alias('__pbt_piv'))",
            "",
            "_norm = _pbt_norm_df().cache()",
            "_q_rows = _norm.collect()",
            "_pivot_df = _norm.groupBy('__pbt_key').pivot('__pbt_piv').count()",
            "_r_rows = _pivot_df.collect()",
            "",
            "_expected = {}",
            "_keys = set()",
            "_pivots = set()",
            "for _row in _q_rows:",
            "    _k = _row['__pbt_key']",
            "    _p = _row['__pbt_piv']",
            "    _keys.add(_k)",
            "    _pivots.add(_p)",
            "    _expected[(_k, _p)] = _expected.get((_k, _p), 0) + 1",
            "",
            "_pivot_cols = [c for c in _pivot_df.columns if c != '__pbt_key']",
            "_missing_cols = sorted([p for p in _pivots if p not in _pivot_cols])",
            "assert not _missing_cols, f'pivot count multiplicity violated: missing pivot columns {_missing_cols}'",
            "_extra_cols = sorted([c for c in _pivot_cols if c not in _pivots])",
            "assert not _extra_cols, f'pivot count multiplicity violated: unexpected pivot columns {_extra_cols}'",
            "",
            "_out_by_key = {}",
            "for _row in _r_rows:",
            "    _d = _row.asDict(recursive=False)",
            "    assert '__pbt_key' in _d, 'pivot count multiplicity violated: output lacks group key column'",
            "    _k = _d['__pbt_key']",
            "    assert _k not in _out_by_key, f'pivot count multiplicity violated: duplicate output row for key {_k!r}'",
            "    _out_by_key[_k] = _d",
            "",
            "assert set(_out_by_key.keys()) == _keys, (",
            "    f'pivot count multiplicity violated: output keys {set(_out_by_key.keys())!r} != input keys {_keys!r}')",
            "",
            "for _k in _keys:",
            "    _d = _out_by_key[_k]",
            "    for _p in _pivots:",
            "        _actual = _d.get(_p)",
            "        if _actual is None:",
            "            _actual = 0",
            "        _want = _expected.get((_k, _p), 0)",
            "        assert _actual == _want, (",
            "            f'pivot count multiplicity violated for key={_k!r}, pivot={_p!r}: got {_actual!r}, expected {_want!r}')",
            "",
            "_norm.unpersist()",
        ]