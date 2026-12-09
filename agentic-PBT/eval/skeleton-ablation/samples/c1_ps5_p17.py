class ToDFRenamesColumnsRowsEqual(OperatorSpec):
    op_name = "toDF"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _p17_new_names(cols):",
            "    _salt = 0",
            "    while True:",
            "        _names = [f'__p17_todf_renamed_{_salt}_{i}__' for i in range(len(cols))]",
            "        if all(_old != _new for _old, _new in zip(cols, _names)):",
            "            return _names",
            "        _salt += 1",
            "",
            "def _p17_positional(rows):",
            "    return [tuple(_row) for _row in rows]",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    _new_names = _p17_new_names({sink}.columns)",
            f"    _out = {sink}.toDF(*_new_names)",
            "    assert _out.columns == _new_names, (",
            "        f'toDF listing violated: columns {_out.columns} != {_new_names}')",
            "    return _out.collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _p17_positional(_run_q())",
            "_r = _p17_positional(_run_r())",
            "assert len(_q) == len(_r), (",
            "    f'toDF listing violated: count changed from {len(_q)} to {len(_r)}')",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'toDF listing violated: positional row bag changed: {_msg}'",
        ]