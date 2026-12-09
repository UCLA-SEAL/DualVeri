class UnionByNameRowsNameAlignedBagUnion(OperatorSpec):
    op_name = "unionByName"
    min_version = "2.3"
    is_binary = True

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _p45_quote_col_name(_name):",
            "    return '`' + _name.replace('`', '``') + '`'",
            "",
            "def _run_p45():",
            *indented,
            f"    _left = {sink}",
            f"    _right = {q2_expr}",
            "    _left_cols = list(_left.columns)",
            "    _right_cols = list(_right.columns)",
            "    assert len(_left_cols) == len(set(_left_cols)), (",
            "        f'unionByName listing violated: duplicate column names on left: {_left_cols}')",
            "    assert len(_right_cols) == len(set(_right_cols)), (",
            "        f'unionByName listing violated: duplicate column names on right: {_right_cols}')",
            "    assert set(_left_cols) == set(_right_cols), (",
            "        f'unionByName precondition violated: left columns {_left_cols} != right columns {_right_cols}')",
            "    _left = _left.cache()",
            "    _right = _right.cache()",
            "    try:",
            "        _left_count = _left.count()",
            "        _right_count = _right.count()",
            "        _expected = _left.collect() + _right.select(",
            "            *[_p45_quote_col_name(_c) for _c in _left_cols]",
            "        ).collect()",
            "        _actual = _left.unionByName(_right).collect()",
            "        return _actual, _expected, _left_count, _right_count",
            "    finally:",
            "        _left.unpersist()",
            "        _right.unpersist()",
            "",
            "from pbt.util import compare_collected",
            "_actual, _expected, _left_count, _right_count = _run_p45()",
            "assert len(_actual) == _left_count + _right_count, (",
            "    f'unionByName listing violated: count {len(_actual)} != '",
            "    f'{_left_count} + {_right_count}')",
            "_ok, _msg = compare_collected(_actual, _expected)",
            "assert _ok, f'unionByName listing violated: {_msg}'",
        ]