class GroupByBoolOrMatchesInputDisjunction(OperatorSpec):
    op_name = "groupBy_bool_or"
    min_version = "3.5"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory

        try:
            self._key_expr = ExprFactory(["int"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
        except Exception:
            self._key_expr = "F.lit(0)"

        try:
            self._value_expr = ExprFactory(["bool"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
        except Exception:
            self._value_expr = "F.lit(None).cast('boolean')"

        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _key_expr = getattr(self, "_key_expr", "F.lit(0)")
        _value_expr = getattr(self, "_value_expr", "F.lit(None).cast('boolean')")

        return [
            f"_p93_key_expr = ({_key_expr})",
            f"_p93_value_expr = ({_value_expr})",
            "",
            "def _run_actual():",
            *indented,
            f"    _p93_prepared = {sink}.select(",
            "        _p93_key_expr.cast('string').alias('__p93_key'),",
            "        _p93_value_expr.cast('boolean').alias('__p93_raw_bool')",
            "    )",
            "    _p93_input = _p93_prepared.select(",
            "        F.col('__p93_key'),",
            "        F.when(",
            "            F.pmod(F.hash(F.col('__p93_key')), F.lit(7)) == F.lit(0),",
            "            F.lit(None).cast('boolean')",
            "        ).otherwise(F.col('__p93_raw_bool')).alias('__p93_bool')",
            "    )",
            "    return _p93_input.groupBy(F.col('__p93_key')).agg(",
            "        F.bool_or(F.col('__p93_bool')).alias('__p93_val')",
            "    ).collect()",
            "",
            "def _run_expected():",
            *indented,
            f"    _p93_prepared = {sink}.select(",
            "        _p93_key_expr.cast('string').alias('__p93_key'),",
            "        _p93_value_expr.cast('boolean').alias('__p93_raw_bool')",
            "    )",
            "    _p93_input = _p93_prepared.select(",
            "        F.col('__p93_key'),",
            "        F.when(",
            "            F.pmod(F.hash(F.col('__p93_key')), F.lit(7)) == F.lit(0),",
            "            F.lit(None).cast('boolean')",
            "        ).otherwise(F.col('__p93_raw_bool')).alias('__p93_bool')",
            "    )",
            "    _p93_grouped = _p93_input.groupBy(F.col('__p93_key')).agg(",
            "        F.count(F.col('__p93_bool')).alias('__p93_nonnull'),",
            "        F.sum(",
            "            F.when(F.col('__p93_bool') == F.lit(True), F.lit(1))",
            "             .otherwise(F.lit(0))",
            "        ).alias('__p93_true_count')",
            "    )",
            "    return _p93_grouped.select(",
            "        F.col('__p93_key'),",
            "        F.when(",
            "            F.col('__p93_nonnull') == F.lit(0),",
            "            F.lit(None).cast('boolean')",
            "        ).otherwise(F.col('__p93_true_count') > F.lit(0)).alias('__p93_val')",
            "    ).collect()",
            "",
            "from pbt.util import compare_collected",
            "_p93_actual = _run_actual()",
            "_p93_expected = _run_expected()",
            "_p93_ok, _p93_msg = compare_collected(_p93_actual, _p93_expected)",
            "assert _p93_ok, f'groupBy bool_or listing violated: {_p93_msg}'",
        ]