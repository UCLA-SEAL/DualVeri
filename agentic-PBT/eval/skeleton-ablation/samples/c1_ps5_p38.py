class OffsetOutputSubset(OperatorSpec):
    op_name = "offset"
    min_version = "3.4"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)
        if rng is not None and hasattr(rng, "randint"):
            self._k = rng.randint(0, 20)
        else:
            import random
            self._k = random.randint(0, 20)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_k = {self._k}",
            "",
            "def _run_q_df():",
            *indented,
            f"    return {sink}",
            "",
            "_df = _run_q_df().cache()",
            "_q = _df.collect()",
            "_r = _df.offset(_k).collect()",
            "_df.unpersist()",
            "",
            "from pbt.util import compare_subset_collected",
            "_expected_count = max(len(_q) - _k, 0)",
            "assert len(_r) == _expected_count, (",
            "    f'offset listing violated: count {len(_r)} != expected {_expected_count} '",
            "    f'for input count {len(_q)} and offset {_k}'",
            ")",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'offset listing violated: {_msg}'",
        ]