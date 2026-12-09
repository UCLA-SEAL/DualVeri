class SampleByFixedSeedOutputSubset(OperatorSpec):
    op_name = "sampleBy"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._col_expr = "F.lit(0)"
        self._fraction = 0.5
        self._seed = 8675309
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_sampleby_col = {self._col_expr}",
            f"_sampleby_fractions = {{0: {self._fraction!r}}}",
            f"_sampleby_seed = {self._seed!r}",
            "",
            "def _run_sampleby_all():",
            *indented,
            f"    _base_df = {sink}.cache()",
            "    try:",
            "        _q = _base_df.collect()",
            "        _r1 = _base_df.sampleBy(_sampleby_col, _sampleby_fractions, seed=_sampleby_seed).collect()",
            "        _r2 = _base_df.sampleBy(_sampleby_col, _sampleby_fractions, seed=_sampleby_seed).collect()",
            "        return _q, _r1, _r2",
            "    finally:",
            "        _base_df.unpersist()",
            "",
            "from pbt.util import compare_collected, compare_subset_collected",
            "_q, _r1, _r2 = _run_sampleby_all()",
            "assert len(_r1) <= len(_q), (",
            "    f'sampleBy listing violated: count {len(_r1)} > {len(_q)}')",
            "_ok_det, _msg_det = compare_collected(_r1, _r2)",
            "assert _ok_det, f'sampleBy fixed-seed determinism violated: {_msg_det}'",
            "_ok_sub, _msg_sub = compare_subset_collected(_r1, _q)",
            "assert _ok_sub, f'sampleBy listing violated: {_msg_sub}'",
        ]