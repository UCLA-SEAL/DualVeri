class LocalCheckpointRowsEqual(OperatorSpec):
    op_name = "localCheckpoint"
    min_version = "2.1"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.localCheckpoint().collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'localCheckpoint rows-equal violated: {_msg}'",
        ]