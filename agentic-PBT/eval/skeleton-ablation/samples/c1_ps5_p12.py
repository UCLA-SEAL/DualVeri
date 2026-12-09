class LimitOutputSubset(OperatorSpec):
    op_name = "limit"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random

        rng = getattr(ctx, "rng", None)
        if rng is None:
            rng = getattr(ctx, "random", None)
        if rng is None and hasattr(ctx, "randint"):
            rng = ctx

        if rng is not None and hasattr(rng, "integers"):
            self._n = int(rng.integers(0, 51))
        elif rng is not None and hasattr(rng, "randint"):
            self._n = int(rng.randint(0, 50))
        else:
            self._n = random.randint(0, 50)

        self._n = max(0, self._n)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_n = {repr(self._n)}",
            "",
            "def _run_limit_pair():",
            *indented,
            f"    _df = {sink}.cache()",
            "    try:",
            "        _q = _df.collect()",
            "        _r = _df.limit(_n).collect()",
            "    finally:",
            "        _df.unpersist()",
            "    return _q, _r",
            "",
            "from pbt.util import compare_subset_collected",
            "_q, _r = _run_limit_pair()",
            "assert len(_r) <= _n, (",
            "    f'limit listing violated: count {len(_r)} > limit {_n}')",
            "assert len(_r) <= len(_q), (",
            "    f'limit listing violated: count {len(_r)} > input count {len(_q)}')",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'limit listing violated: {_msg}'",
        ]