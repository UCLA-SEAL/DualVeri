class GroupByCountIfMatchesInputTrueMultiplicity(OperatorSpec):
    op_name = "groupBy.agg(count_if)"
    min_version = "3.5"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory

        self._key = ExprFactory(["bool"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        self._cond = ExprFactory(["bool"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p88_key = {self._key}",
            f"_p88_cond = {self._cond}",
            "",
            "def _run_pair():",
            *indented,
            f"    _p88_base = {sink}.cache()",
            "    _p88_base.count()",
            "    try:",
            "        _p88_actual_df = (",
            "            _p88_base",
            "            .groupBy(_p88_key.alias('__p88_key'))",
            "            .agg(F.count_if(_p88_cond).alias('__p88_count'))",
            "            .select(",
            "                F.col('__p88_key').alias('key'),",
            "                F.col('__p88_count').cast('long').alias('count')",
            "            )",
            "        )",
            "        _p88_expected_df = (",
            "            _p88_base",
            "            .select(",
            "                _p88_key.alias('__p88_key'),",
            "                F.when(_p88_cond, F.lit(1)).otherwise(F.lit(0)).alias('__p88_flag')",
            "            )",
            "            .groupBy('__p88_key')",
            "            .agg(F.sum(F.col('__p88_flag')).cast('long').alias('__p88_count'))",
            "            .select(",
            "                F.col('__p88_key').alias('key'),",
            "                F.col('__p88_count').cast('long').alias('count')",
            "            )",
            "        )",
            "        _p88_distinct_keys = (",
            "            _p88_base",
            "            .select(_p88_key.alias('__p88_key'))",
            "            .distinct()",
            "            .count()",
            "        )",
            "        return _p88_actual_df.collect(), _p88_expected_df.collect(), _p88_distinct_keys",
            "    finally:",
            "        _p88_base.unpersist()",
            "",
            "from pbt.util import compare_collected",
            "_p88_actual, _p88_expected, _p88_distinct_keys = _run_pair()",
            "assert len(_p88_actual) == _p88_distinct_keys, (",
            "    f'groupBy count_if listing violated: output row count {len(_p88_actual)} '",
            "    f'!= distinct key count {_p88_distinct_keys}'",
            ")",
            "_p88_ok, _p88_msg = compare_collected(_p88_actual, _p88_expected)",
            "assert _p88_ok, f'groupBy count_if listing violated: {_p88_msg}'",
        ]