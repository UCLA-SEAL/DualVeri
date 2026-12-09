class SelectExprCopiesColumnRowsSuperset(OperatorSpec):
    op_name = "selectExpr"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random
        self._col_offset = random.randrange(1 << 30)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_pbt_col_offset = {getattr(self, '_col_offset', 0)}",
            "",
            "def _pbt_quote_selectexpr_ident(_name):",
            "    return '`' + str(_name).replace('`', '``') + '`'",
            "",
            "def _pbt_pick_selectexpr_col(_cols, _offset):",
            "    _unique = []",
            "    for _c in _cols:",
            "        if _c != '' and _cols.count(_c) == 1:",
            "            _unique.append(_c)",
            "    if not _unique:",
            "        return None",
            "    return _unique[_offset % len(_unique)]",
            "",
            "def _run_pair():",
            *indented,
            f"    _cols = list({sink}.columns)",
            "    _col = _pbt_pick_selectexpr_col(_cols, _pbt_col_offset)",
            "    if _col is None:",
            "        return _col, [], [], []",
            "    _idx = _cols.index(_col)",
            f"    _base = {sink}.cache()",
            "    try:",
            "        _base_rows = _base.collect()",
            "        _expr = _pbt_quote_selectexpr_ident(_col)",
            "        _out = _base.selectExpr(_expr, f'{_expr} AS copy')",
            "        _out_cols = list(_out.columns)",
            "        _q_rows = [(_row[_idx], _row[_idx]) for _row in _base_rows]",
            "        _r_rows = [tuple(_row) for _row in _out.collect()]",
            "        return _col, _out_cols, _q_rows, _r_rows",
            "    finally:",
            "        _base.unpersist()",
            "",
            "from pbt.util import compare_collected",
            "_col, _out_cols, _q, _r = _run_pair()",
            "if _col is not None:",
            "    assert len(_out_cols) == 2, (",
            "        f'selectExpr copy listing violated for column {_col!r}: '",
            "        f'expected 2 output columns, got {_out_cols!r}')",
            "    assert _out_cols[1] == 'copy', (",
            "        f'selectExpr copy listing violated for column {_col!r}: '",
            "        f'alias column is {_out_cols[1]!r}, expected copy')",
            "assert len(_r) == len(_q), (",
            "    f'selectExpr copy listing violated for column {_col!r}: '",
            "    f'count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'selectExpr copy listing violated for column {_col!r}: {_msg}'",
        ]