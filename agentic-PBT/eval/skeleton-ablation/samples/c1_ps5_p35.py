class LeftSemiJoinRowsMatchedLeftSubset(OperatorSpec):
    op_name = "left_semi_join"
    is_binary = True

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _p35_fresh_col(_left, _right):",
            "    _existing = set(_left.columns) | set(_right.columns)",
            "    _base = '__p35_left_semi_key__'",
            "    _name = _base",
            "    _i = 0",
            "    while _name in _existing:",
            "        _i += 1",
            "        _name = f'{_base}{_i}'",
            "    return _name",
            "",
            "def _run_p35():",
            *indented,
            f"    _left = {sink}",
            f"    _right = {q2_expr}",
            "    _tmp = _p35_fresh_col(_left, _right)",
            "    _left_cached = _left.cache()",
            "    _right_cached = _right.cache()",
            "    try:",
            "        _q = _left_cached.collect()",
            "        _right_has_row = len(_right_cached.take(1)) > 0",
            "        _left_keyed = _left_cached.withColumn(_tmp, F.lit(1))",
            "        _right_keyed = _right_cached.select(F.lit(1).alias(_tmp)).distinct()",
            "        _r = _left_keyed.join(_right_keyed, on=_tmp, how='left_semi').drop(_tmp).collect()",
            "        return _q, _right_has_row, _r",
            "    finally:",
            "        _left_cached.unpersist()",
            "        _right_cached.unpersist()",
            "",
            "from pbt.util import compare_collected, compare_subset_collected",
            "_q, _right_has_row, _r = _run_p35()",
            "assert len(_r) <= len(_q), (",
            "    f'left_semi_join listing violated: count {len(_r)} > {len(_q)}')",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'left_semi_join listing violated: {_msg}'",
            "if _right_has_row:",
            "    _ok, _msg = compare_collected(_r, _q)",
            "    assert _ok, f'left_semi_join constant-key match violated: {_msg}'",
            "else:",
            "    assert len(_r) == 0, (",
            "        f'left_semi_join empty-right violated: produced {len(_r)} rows')",
        ]