class GroupBySumDistinctMatchesInputDistinctTotals(OperatorSpec):
    op_name = "groupBy.sumDistinct"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory
        self._key_expr = ExprFactory(["int"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        self._val_expr = ExprFactory(["int"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p50_key = {self._key_expr}",
            f"_p50_val = {self._val_expr}",
            "",
            "def _run_p50():",
            *indented,
            f"    _p50_input = {sink}.cache()",
            "    _p50_input.count()",
            "    _actual_df = (",
            "        _p50_input",
            "        .groupBy(_p50_key.alias('__p50_key'))",
            "        .agg(F.sumDistinct(_p50_val).alias('__p50_sum'))",
            "        .select(F.col('__p50_key'), F.col('__p50_sum'))",
            "    )",
            "    _base = _p50_input.select(",
            "        _p50_key.alias('__p50_key'),",
            "        _p50_val.alias('__p50_val')",
            "    )",
            "    _keys = _base.select(",
            "        F.col('__p50_key').alias('__p50_key_all')",
            "    ).distinct()",
            "    _sums = (",
            "        _base",
            "        .where(F.col('__p50_val').isNotNull())",
            "        .distinct()",
            "        .groupBy(F.col('__p50_key'))",
            "        .agg(F.sum(F.col('__p50_val')).alias('__p50_sum'))",
            "    )",
            "    _expected_df = (",
            "        _keys",
            "        .join(",
            "            _sums,",
            "            F.col('__p50_key_all').eqNullSafe(F.col('__p50_key')),",
            "            'left'",
            "        )",
            "        .select(",
            "            F.col('__p50_key_all').alias('__p50_key'),",
            "            F.col('__p50_sum').alias('__p50_sum')",
            "        )",
            "    )",
            "    _actual = _actual_df.collect()",
            "    _expected = _expected_df.collect()",
            "    _p50_input.unpersist()",
            "    return _actual, _expected",
            "",
            "from pbt.util import compare_collected",
            "_actual, _expected = _run_p50()",
            "assert len(_actual) == len(_expected), (",
            "    f'groupBy.sumDistinct listing violated: row count '",
            "    f'{len(_actual)} != expected {len(_expected)}'",
            ")",
            "_ok, _msg = compare_collected(_actual, _expected)",
            "assert _ok, f'groupBy.sumDistinct listing violated: {_msg}'",
        ]