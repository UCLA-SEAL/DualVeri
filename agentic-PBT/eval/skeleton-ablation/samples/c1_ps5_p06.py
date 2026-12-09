class CoalesceRowsEqual(OperatorSpec):
    op_name = "coalesce"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)
        if rng is not None and hasattr(rng, "randint"):
            self._k = rng.randint(1, 8)
        else:
            self._k = 1
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_k = {int(self._k)}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.coalesce(_k).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'coalesce listing violated: count {len(_r)} != {len(_q)} for k={_k}'",
            ")",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'coalesce listing violated for k={_k}: {_msg}'",
        ]