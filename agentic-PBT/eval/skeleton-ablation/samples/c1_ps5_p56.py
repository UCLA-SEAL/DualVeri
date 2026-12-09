class GlobalAggSumMatchesInputTotal(OperatorSpec):
    op_name = "agg_sum"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._col = "F.lit(1)"
        try:
            from generator.expr.factory import ExprFactory
            self._col = ExprFactory(["int"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
        except Exception:
            pass
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _col = getattr(self, "_col", "F.lit(1)")
        return [
            f"_sum_col = ({_col})",
            "",
            "def _run_input():",
            *indented,
            f"    return {sink}",
            "",
            "_df = _run_input().cache()",
            "_input_rows = _df.select(_sum_col.alias('_v')).collect()",
            "_agg_rows = _df.agg(F.sum(_sum_col).alias('_sum')).collect()",
            "",
            "assert len(_agg_rows) == 1, (",
            "    f'agg sum listing violated: expected one output row, got {len(_agg_rows)}'",
            ")",
            "",
            "_vals = [r[0] for r in _input_rows if r[0] is not None]",
            "_expected = None if len(_vals) == 0 else sum(_vals)",
            "_got = _agg_rows[0][0]",
            "",
            "_same = (",
            "    (_got is None and _expected is None)",
            "    or (_got is not None and _expected is not None and _got == _expected)",
            "    or (_got is not None and _expected is not None and _got != _got and _expected != _expected)",
            ")",
            "assert _same, (",
            "    f'agg sum listing violated: got {_got!r}, expected {_expected!r}, '",
            "    f'non_null_count={len(_vals)}, sample_values={_vals[:20]!r}'",
            ")",
            "_df.unpersist()",
        ]