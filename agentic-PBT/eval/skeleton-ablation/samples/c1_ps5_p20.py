class HintRowsEqual(OperatorSpec):
    op_name = "hint"
    min_version = "2.2"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._strategy = "broadcast"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_strategy = {self._strategy!r}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.hint(_strategy).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'hint rows-equal violated for strategy {_strategy}: {_msg}'",
        ]