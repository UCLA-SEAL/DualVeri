class P13(OperatorSpec):
    op_name = "dropna"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.dropna().collect()",
            "",
            "from pbt.util import compare_subset_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) <= len(_q), ("
            "f'dropna listing violated: count {len(_r)} > {len(_q)}')",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'dropna listing violated: {_msg}'",
        ]