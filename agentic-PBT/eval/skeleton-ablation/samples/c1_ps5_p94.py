class WindowRowNumberAddsSequentialRows(OperatorSpec):
    op_name = "row_number"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_both():",
            *indented,
            f"    _base = {sink}.cache()",
            "    _cols = list(_base.columns)",
            "    _rn_col = '__p94_row_number'",
            "    while _rn_col in _cols:",
            "        _rn_col = '_' + _rn_col",
            "    _q_rows = _base.collect()",
            "    _w = W.orderBy(F.lit(1))",
            "    _r_rows = _base.withColumn(_rn_col, F.row_number().over(_w)).collect()",
            "    _base.unpersist()",
            "    return _q_rows, _r_rows",
            "",
            "from pbt.util import compare_collected",
            "_q, _r = _run_both()",
            "assert len(_r) == len(_q), (",
            "    f'row_number listing violated: count changed from {len(_q)} to {len(_r)}')",
            "_r_without_rn = [tuple(_row[:-1]) for _row in _r]",
            "_ok, _msg = compare_collected(_r_without_rn, _q)",
            "assert _ok, f'row_number listing violated: input rows not preserved: {_msg}'",
            "_rn_values = sorted([_row[-1] for _row in _r])",
            "_expected = list(range(1, len(_q) + 1))",
            "assert _rn_values == _expected, (",
            "    f'row_number listing violated: expected sequential row numbers {_expected}, got {_rn_values}')",
        ]