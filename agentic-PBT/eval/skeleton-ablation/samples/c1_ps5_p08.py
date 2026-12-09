class RepartitionRowsEqual(OperatorSpec):
    op_name = "repartition"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random

        rng = getattr(ctx, "rng", None) if ctx is not None else None
        if rng is None:
            rng = getattr(ctx, "random", None) if ctx is not None else None

        if rng is not None and hasattr(rng, "randint"):
            self._k = rng.randint(1, 16)
        elif rng is not None and hasattr(rng, "integers"):
            self._k = int(rng.integers(1, 17))
        else:
            self._k = random.randint(1, 16)

        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_k = {self._k}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.repartition(_k).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'repartition listing violated for k={_k}: {_msg}'",
        ]