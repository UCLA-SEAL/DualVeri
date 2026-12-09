class WithColumnsAddsColumnsRowsSuperset(OperatorSpec):
    op_name = "withColumns"
    min_version = "3.3"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random

        pool = [
            "F.lit(None).cast('string')",
            "F.lit(0)",
            "F.lit(1).cast('long')",
            "F.lit(True)",
            "F.lit(False)",
            "F.lit('p53')",
            "F.lit(3.25).cast('double')",
        ]
        k = random.randint(1, 3)
        self._exprs = [random.choice(pool) for _ in range(k)]
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        exprs = getattr(self, "_exprs", ["F.lit(1)"])
        expr_list = "[" + ", ".join(exprs) + "]"

        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    _p53_orig_cols = list({sink}.columns)",
            "    _p53_n = len(_p53_orig_cols)",
            "    _p53_existing_lower = {str(_p53_c).lower() for _p53_c in _p53_orig_cols}",
            f"    _p53_exprs = {expr_list}",
            "    _p53_new_cols = {}",
            "    _p53_i = 0",
            "    while len(_p53_new_cols) < len(_p53_exprs):",
            "        _p53_name = f'__p53_withcolumns_{_p53_i}'",
            "        if _p53_name.lower() not in _p53_existing_lower:",
            "            _p53_new_cols[_p53_name] = _p53_exprs[len(_p53_new_cols)]",
            "            _p53_existing_lower.add(_p53_name.lower())",
            "        _p53_i += 1",
            f"    _p53_out_df = {sink}.withColumns(_p53_new_cols)",
            "    assert _p53_out_df.columns[:_p53_n] == _p53_orig_cols, (",
            "        f'withColumns listing violated: original column prefix changed: '",
            "        f'{_p53_out_df.columns[:_p53_n]} != {_p53_orig_cols}')",
            "    _p53_out = _p53_out_df.collect()",
            "    return [tuple(_p53_row)[:_p53_n] for _p53_row in _p53_out]",
            "",
            "from pbt.util import compare_collected",
            "_q = [tuple(_p53_row) for _p53_row in _run_q()]",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'withColumns listing violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'withColumns listing violated after projecting to original columns: {_msg}'",
        ]