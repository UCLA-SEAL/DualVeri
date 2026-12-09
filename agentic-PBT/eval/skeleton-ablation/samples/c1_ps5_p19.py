class AliasRowsEqual(OperatorSpec):
    op_name = "alias"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "_alias_name = 'alias_rows_equal_alias'",
            "",
            "def _run_q_df():",
            *indented,
            f"    return {sink}",
            "",
            "from pbt.util import compare_collected",
            "_base_df = _run_q_df().cache()",
            "try:",
            "    _q = _base_df.collect()",
            "    _r = _base_df.alias(_alias_name).collect()",
            "finally:",
            "    _base_df.unpersist()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'alias rows-equal violated: {_msg}'",
        ]