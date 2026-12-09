class WithColumnsRenamedRowsEqual(OperatorSpec):
    op_name = "withColumnsRenamed"
    min_version = "3.4"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return [tuple(_row) for _row in {sink}.collect()]",
            "",
            "def _run_r():",
            *indented,
            f"    _cols = list({sink}.columns)",
            "    if len(_cols) != len(set(_cols)):",
            "        _rename_map = {}",
            "    else:",
            "        _existing = set(_cols)",
            "        _base = '__p60_withColumnsRenamed__'",
            "        _nonce = 0",
            "        while any((f'{_base}{_nonce}_{_i}' in _existing) for _i in range(len(_cols))):",
            "            _nonce += 1",
            "        _rename_map = {_c: f'{_base}{_nonce}_{_i}' for _i, _c in enumerate(_cols)}",
            f"    return [tuple(_row) for _row in {sink}.withColumnsRenamed(_rename_map).collect()]",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'withColumnsRenamed listing violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'withColumnsRenamed listing violated: {_msg}'",
        ]