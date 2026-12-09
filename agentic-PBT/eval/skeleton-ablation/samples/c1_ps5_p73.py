class GlobalAggCountDistinctMatchesInputDistinctValues(OperatorSpec):
    op_name = "agg_countDistinct"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random
        rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)
        if rng is not None and hasattr(rng, "randrange"):
            self._choice = rng.randrange(2**31)
        else:
            self._choice = random.randrange(2**31)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        choice = int(getattr(self, "_choice", 0))
        return [
            f"_p73_choice = {choice}",
            "",
            "def _p73_supported_countdistinct_type(_dt):",
            "    if isinstance(_dt, MapType):",
            "        return False",
            "    if isinstance(_dt, ArrayType):",
            "        return _p73_supported_countdistinct_type(_dt.elementType)",
            "    if isinstance(_dt, StructType):",
            "        return all(_p73_supported_countdistinct_type(f.dataType) for f in _dt.fields)",
            "    return True",
            "",
            "def _p73_quoted_col(_name):",
            "    return '`' + _name.replace('`', '``') + '`'",
            "",
            "def _run_p73():",
            *indented,
            f"    _df = {sink}.cache()",
            "    try:",
            "        _df.count()",
            "        _fields = [f for f in _df.schema.fields if _p73_supported_countdistinct_type(f.dataType)]",
            "        if _fields:",
            "            _field = _fields[_p73_choice % len(_fields)]",
            "            _expr = F.col(_p73_quoted_col(_field.name))",
            "            _desc = _field.name",
            "        else:",
            "            _expr = F.lit(1)",
            "            _desc = '<literal 1: no supported input column>'",
            "        _out = _df.agg(F.countDistinct(_expr).alias('_p73_cnt')).collect()",
            "        _expected = (",
            "            _df.select(_expr.alias('_p73_v'))",
            "               .where(F.col('_p73_v').isNotNull())",
            "               .distinct()",
            "               .count()",
            "        )",
            "        return _out, _expected, _desc",
            "    finally:",
            "        _df.unpersist()",
            "",
            "_p73_out, _p73_expected, _p73_desc = _run_p73()",
            "assert len(_p73_out) == 1, (",
            "    f'countDistinct global agg violated for {_p73_desc!r}: '",
            "    f'expected exactly one output row, got {len(_p73_out)} rows: {_p73_out}'",
            ")",
            "_p73_actual = _p73_out[0][0]",
            "assert _p73_actual == _p73_expected, (",
            "    f'countDistinct global agg violated for {_p73_desc!r}: '",
            "    f'actual {_p73_actual} != expected distinct non-null count {_p73_expected}'",
            ")",
        ]