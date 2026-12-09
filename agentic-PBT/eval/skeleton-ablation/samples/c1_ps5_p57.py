class RepartitionByRangeRowsEqual(OperatorSpec):
    op_name = "repartitionByRange"
    min_version = "2.4"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random

        rng = getattr(ctx, "rng", None)
        if rng is None:
            rng = getattr(ctx, "random", None)
        if rng is None:
            rng = random

        self._num_partitions = rng.randint(1, 8)
        self._range_col = "F.lit(0)"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_num_partitions = {self._num_partitions}",
            f"_range_col = {self._range_col}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.repartitionByRange(_num_partitions, _range_col).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), ("
            "f'repartitionByRange listing violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'repartitionByRange listing violated: {_msg}'",
        ]