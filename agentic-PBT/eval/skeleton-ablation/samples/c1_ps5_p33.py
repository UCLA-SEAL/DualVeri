class ObserveRowsEqual(OperatorSpec):
    op_name = "observe"
    min_version = "3.3"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._obs_name = "p33_observe_rows_equal"
        self._obs_exprs = "[F.count(F.lit(1)).alias('p33_count')]"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_obs_name = {self._obs_name!r}",
            f"_obs_exprs = {self._obs_exprs}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.observe(_obs_name, *_obs_exprs).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'observe listing violated: {_msg}'",
        ]