class GlobalAggCountMatchesInputMultiplicity(OperatorSpec):
    op_name = "agg_count_star"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q_and_r():",
            *indented,
            f"    _df = {sink}.cache()",
            "    try:",
            "        _input_rows = _df.collect()",
            "        _agg_rows = _df.agg(F.count('*')).collect()",
            "    finally:",
            "        _df.unpersist()",
            "    return _input_rows, _agg_rows",
            "",
            "_input_rows, _agg_rows = _run_q_and_r()",
            "assert len(_agg_rows) == 1, (",
            "    f'global agg count violated: expected exactly one output row, got {len(_agg_rows)}')",
            "_actual_count = _agg_rows[0][0]",
            "_expected_count = len(_input_rows)",
            "assert _actual_count == _expected_count, (",
            "    f'global agg count violated: count {_actual_count} != input multiplicity {_expected_count}')",
        ]