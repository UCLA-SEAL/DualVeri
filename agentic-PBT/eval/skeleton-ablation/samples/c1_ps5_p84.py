class GlobalAggCollectSetMatchesInputDistinctValues(OperatorSpec):
    op_name = "agg_collect_set"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory
        expr = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        self._expr = expr.emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p84_expr = {self._expr}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}",
            "",
            "_p84_base = _run_q()",
            "_p84_projected = _p84_base.select(_p84_expr.alias('__p84_v')).persist()",
            "try:",
            "    _ = _p84_projected.collect()",
            "    _p84_expected = (",
            "        _p84_projected",
            "        .where(F.col('__p84_v').isNotNull())",
            "        .distinct()",
            "    )",
            "    _p84_actual_agg = _p84_projected.agg(",
            "        F.collect_set(F.col('__p84_v')).alias('__p84_set')",
            "    )",
            "    _p84_rows = _p84_actual_agg.collect()",
            "    assert len(_p84_rows) == 1, (",
            "        f'collect_set global agg violated: expected one output row, got {len(_p84_rows)}'",
            "    )",
            "    _p84_arr = _p84_rows[0]['__p84_set']",
            "    assert _p84_arr is not None, (",
            "        'collect_set global agg violated: array field is None'",
            "    )",
            "    assert isinstance(_p84_arr, list), (",
            "        f'collect_set global agg violated: expected list array field, got {type(_p84_arr)}'",
            "    )",
            "    _p84_actual = _p84_actual_agg.select(",
            "        F.explode(F.col('__p84_set')).alias('__p84_v')",
            "    )",
            "    _p84_missing = _p84_expected.exceptAll(_p84_actual).limit(1).count()",
            "    _p84_unexpected = _p84_actual.exceptAll(_p84_expected).limit(1).count()",
            "    assert _p84_missing == 0 and _p84_unexpected == 0, (",
            "        f'collect_set global agg violated: missing={_p84_missing}, '",
            "        f'unexpected={_p84_unexpected}, actual_array={_p84_arr!r}'",
            "    )",
            "finally:",
            "    _p84_projected.unpersist()",
        ]