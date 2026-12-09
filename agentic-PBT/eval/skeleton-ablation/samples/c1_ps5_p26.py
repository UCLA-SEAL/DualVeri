class SampleWithoutReplacementOutputSubset(OperatorSpec):
    op_name = "sample"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        import random

        rng = getattr(ctx, "rng", None)
        if rng is None:
            rng = getattr(ctx, "random", None)
        if rng is None:
            rng = random

        edge_fractions = [0.0, 1.0]
        if hasattr(rng, "choice") and rng.random() < 0.25:
            self._fraction = rng.choice(edge_fractions)
        else:
            self._fraction = float(rng.random())

        if hasattr(rng, "randint"):
            self._seed = int(rng.randint(0, 2**31 - 1))
        else:
            self._seed = int(random.randint(0, 2**31 - 1))

        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_fraction = {self._fraction!r}",
            f"_seed = {self._seed!r}",
            "",
            "def _run_q_df():",
            *indented,
            f"    return {sink}",
            "",
            "_base = _run_q_df().cache()",
            "_q = _base.collect()",
            "_r = _base.sample(_fraction, seed=_seed).collect()",
            "",
            "from pbt.util import compare_subset_collected",
            "assert len(_r) <= len(_q), (",
            "    f'sample listing violated: count {len(_r)} > {len(_q)}'",
            ")",
            "_ok, _msg = compare_subset_collected(_r, _q)",
            "assert _ok, f'sample listing violated: {_msg}'",
            "_base.unpersist()",
        ]