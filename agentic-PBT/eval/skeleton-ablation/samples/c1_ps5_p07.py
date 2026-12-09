class SelectRowsEqualInputProjection(OperatorSpec):
    op_name = "select"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random
        self._mode = random.randrange(6)
        self._stride = random.randint(1, 4)
        self._offset = random.randint(0, 3)
        self._reverse = random.choice([False, True])
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_select_mode = {self._mode}",
            f"_select_stride = {self._stride}",
            f"_select_offset = {self._offset}",
            f"_select_reverse = {self._reverse!r}",
            "",
            "def _quote_top_level_col(_c):",
            "    return '`' + _c.replace('`', '``') + '`'",
            "",
            "def _choose_select_cols(_all_cols):",
            "    _counts = {}",
            "    for _c in _all_cols:",
            "        _counts[_c] = _counts.get(_c, 0) + 1",
            "    _cols = [_c for _c in _all_cols if _counts[_c] == 1]",
            "    if not _cols:",
            "        return []",
            "    if _select_mode == 0:",
            "        _chosen = list(_cols)",
            "    elif _select_mode == 1:",
            "        _chosen = [_c for _i, _c in enumerate(_cols) "
            "if (_i + _select_offset) % _select_stride == 0]",
            "    elif _select_mode == 2:",
            "        _n = 1 + (_select_offset % len(_cols))",
            "        _chosen = _cols[:_n]",
            "    elif _select_mode == 3:",
            "        _n = 1 + (_select_offset % len(_cols))",
            "        _chosen = _cols[-_n:]",
            "    elif _select_mode == 4:",
            "        _chosen = [_cols[_select_offset % len(_cols)]]",
            "    else:",
            "        _chosen = []",
            "    if _select_reverse:",
            "        _chosen = list(reversed(_chosen))",
            "    return _chosen",
            "",
            "def _run_both():",
            *indented,
            f"    _base = {sink}.cache()",
            "    try:",
            "        _cols = _choose_select_cols(list(_base.columns))",
            "        _q = _base.collect()",
            "        _select_exprs = [F.col(_quote_top_level_col(_c)) for _c in _cols]",
            "        _r = _base.select(*_select_exprs).collect()",
            "        return _cols, _q, _r",
            "    finally:",
            "        _base.unpersist()",
            "",
            "from pbt.util import compare_collected",
            "_cols, _q, _r = _run_both()",
            "_expected = [tuple(_row[_c] for _c in _cols) for _row in _q]",
            "_actual = [tuple(_row) for _row in _r]",
            "assert len(_actual) == len(_expected), (",
            "    f'select listing violated for cols {_cols!r}: '",
            "    f'count {len(_actual)} != {len(_expected)}')",
            "_ok, _msg = compare_collected(_actual, _expected)",
            "assert _ok, f'select listing violated for cols {_cols!r}: {_msg}'",
        ]