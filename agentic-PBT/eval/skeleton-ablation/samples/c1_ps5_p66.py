class UnpersistRowsEqual(OperatorSpec):
    op_name = "unpersist"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.unpersist().collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'unpersist rows-equal violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'unpersist rows-equal violated: {_msg}'",
        ]