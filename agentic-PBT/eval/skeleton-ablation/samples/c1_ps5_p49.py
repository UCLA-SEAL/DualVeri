class ExplodeOuterArrayRowsFlattenPreserveNullEmpty(OperatorSpec):
    op_name = "explode_outer"
    min_version = "2.3"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        try:
            from generator.expr.factory import ExprFactory
            self._array_expr = ExprFactory(["array"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
        except Exception:
            self._array_expr = "F.from_json(F.lit('[]'), 'array<int>')"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _array_expr = getattr(
            self, "_array_expr", "F.from_json(F.lit('[]'), 'array<int>')"
        )
        return [
            f"_p49_array_expr = {_array_expr}",
            "",
            "def _run_q():",
            *indented,
            f"    _p49_with_id = {sink}.withColumn('__p49_eo_rid', F.monotonically_increasing_id())",
            "    _p49_base = _p49_with_id.withColumn('__p49_eo_arr', _p49_array_expr)",
            "    return _p49_base.select(",
            "        F.col('__p49_eo_rid').alias('__p49_eo_rid'),",
            "        F.col('__p49_eo_arr').alias('__p49_eo_arr'),",
            "        F.explode_outer(F.col('__p49_eo_arr')).alias('__p49_eo_elem')",
            "    ).collect()",
            "",
            "def _p49_norm(_v):",
            "    if _v is None:",
            "        return ('none',)",
            "    if isinstance(_v, float):",
            "        if _v != _v:",
            "            return ('float_nan',)",
            "        return ('float', _v)",
            "    if isinstance(_v, (bool, int, str, bytes)):",
            "        return (type(_v).__name__, _v)",
            "    if isinstance(_v, bytearray):",
            "        return ('bytearray', bytes(_v))",
            "    if hasattr(_v, 'asDict') and callable(getattr(_v, 'asDict')):",
            "        return ('row', tuple(_p49_norm(_x) for _x in tuple(_v)))",
            "    if isinstance(_v, (list, tuple)):",
            "        return (type(_v).__name__, tuple(_p49_norm(_x) for _x in _v))",
            "    if isinstance(_v, dict):",
            "        _items = [(_p49_norm(_k), _p49_norm(_val)) for _k, _val in _v.items()]",
            "        return ('dict', tuple(sorted(_items, key=lambda _kv: repr(_kv[0]))))",
            "    return (type(_v).__name__, repr(_v))",
            "",
            "def _p49_counts(_vals):",
            "    _out = {}",
            "    for _v in _vals:",
            "        _k = _p49_norm(_v)",
            "        _out[_k] = _out.get(_k, 0) + 1",
            "    return _out",
            "",
            "_rows = _run_q()",
            "_groups = {}",
            "for _row in _rows:",
            "    _groups.setdefault(_row['__p49_eo_rid'], []).append(_row)",
            "",
            "for _rid, _grp in _groups.items():",
            "    _arr = _grp[0]['__p49_eo_arr']",
            "    _arr_norm = _p49_norm(_arr)",
            "    for _row in _grp[1:]:",
            "        assert _p49_norm(_row['__p49_eo_arr']) == _arr_norm, (",
            "            f'explode_outer listing violated: input array changed within row id {_rid}'",
            "        )",
            "    if _arr is None or len(_arr) == 0:",
            "        assert len(_grp) == 1, (",
            "            f'explode_outer listing violated: null/empty array at row id {_rid} '",
            "            f'produced {len(_grp)} rows instead of 1'",
            "        )",
            "        assert _grp[0]['__p49_eo_elem'] is None, (",
            "            f'explode_outer listing violated: null/empty array at row id {_rid} '",
            "            f'produced non-null exploded value {_grp[0][\"__p49_eo_elem\"]!r}'",
            "        )",
            "    else:",
            "        assert len(_grp) == len(_arr), (",
            "            f'explode_outer listing violated: array at row id {_rid} has length {len(_arr)} '",
            "            f'but produced {len(_grp)} rows'",
            "        )",
            "        _expected = _p49_counts(_arr)",
            "        _actual = _p49_counts([_row['__p49_eo_elem'] for _row in _grp])",
            "        assert _actual == _expected, (",
            "            f'explode_outer listing violated: exploded values for row id {_rid} do not '",
            "            f'match array elements; expected {_expected}, got {_actual}'",
            "        )",
        ]