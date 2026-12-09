class P46_GroupByCountDistinctMatchesInputDistinctValues(OperatorSpec):
    op_name = "groupBy_countDistinct"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._key_expr = None
        self._val_expr = None
        try:
            from generator.expr.factory import ExprFactory
            self._key_expr = ExprFactory(["bool"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
            self._val_expr = ExprFactory(["bool"]).get_expr(
                ctx=ctx, from_tables=[sink_name]
            ).emit_code()
        except Exception:
            import random
            rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None) or random
            self._key_index = rng.randrange(97)
            self._val_index = rng.randrange(97)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        lines = []

        if getattr(self, "_key_expr", None) is not None and getattr(self, "_val_expr", None) is not None:
            lines.extend([
                f"_p46_key_expr = {self._key_expr}",
                f"_p46_val_expr = {self._val_expr}",
                "",
            ])
            projection_lines = [
                f"    _projected = {sink}.select(",
                "        _p46_key_expr.alias('__p46_key'),",
                "        _p46_val_expr.alias('__p46_val')",
                "    )",
            ]
        else:
            key_index = getattr(self, "_key_index", 0)
            val_index = getattr(self, "_val_index", 1)
            lines.extend([
                f"_p46_key_index = {key_index}",
                f"_p46_val_index = {val_index}",
                "",
                "def _p46_quote_col(_name):",
                "    return '`' + _name.replace('`', '``') + '`'",
                "",
                "def _p46_safe_key_type(_dt):",
                "    return isinstance(_dt, (",
                "        BooleanType, ByteType, ShortType, IntegerType, LongType,",
                "        StringType, DateType, TimestampType, DecimalType",
                "    ))",
                "",
                "def _p46_safe_val_type(_dt):",
                "    return isinstance(_dt, (",
                "        BooleanType, ByteType, ShortType, IntegerType, LongType,",
                "        FloatType, DoubleType, StringType, DateType, TimestampType, DecimalType",
                "    ))",
                "",
                "def _p46_runtime_exprs(_df):",
                "    _key_fields = [f for f in _df.schema.fields if _p46_safe_key_type(f.dataType)]",
                "    _val_fields = [f for f in _df.schema.fields if _p46_safe_val_type(f.dataType)]",
                "    if _key_fields:",
                "        _kf = _key_fields[_p46_key_index % len(_key_fields)]",
                "        _key = F.col(_p46_quote_col(_kf.name))",
                "    else:",
                "        _key = F.lit(0)",
                "    if _val_fields:",
                "        _vf = _val_fields[_p46_val_index % len(_val_fields)]",
                "        _val = F.col(_p46_quote_col(_vf.name))",
                "    else:",
                "        _val = F.lit(0)",
                "    return _key, _val",
                "",
            ])
            projection_lines = [
                f"    _p46_key_expr, _p46_val_expr = _p46_runtime_exprs({sink})",
                f"    _projected = {sink}.select(",
                "        _p46_key_expr.alias('__p46_key'),",
                "        _p46_val_expr.alias('__p46_val')",
                "    )",
            ]

        lines.extend([
            "def _run_p46():",
            *indented,
            *projection_lines,
            "    _projected = _projected.cache()",
            "    try:",
            "        _projected.count()",
            "        _actual_df = _projected.groupBy(F.col('__p46_key')).agg(",
            "            F.countDistinct(F.col('__p46_val')).cast('long').alias('__p46_cnt')",
            "        ).select(",
            "            F.col('__p46_key').alias('__p46_key'),",
            "            F.col('__p46_cnt').alias('__p46_cnt')",
            "        )",
            "",
            "        _zero_df = _projected.select(F.col('__p46_key')).distinct().select(",
            "            F.col('__p46_key').alias('__p46_key'),",
            "            F.lit(0).cast('long').alias('__p46_inc')",
            "        )",
            "        _one_df = _projected.where(F.col('__p46_val').isNotNull()).select(",
            "            F.col('__p46_key'), F.col('__p46_val')",
            "        ).distinct().select(",
            "            F.col('__p46_key').alias('__p46_key'),",
            "            F.lit(1).cast('long').alias('__p46_inc')",
            "        )",
            "        _expected_df = _zero_df.unionByName(_one_df).groupBy(F.col('__p46_key')).agg(",
            "            F.sum(F.col('__p46_inc')).cast('long').alias('__p46_cnt')",
            "        ).select(",
            "            F.col('__p46_key').alias('__p46_key'),",
            "            F.col('__p46_cnt').alias('__p46_cnt')",
            "        )",
            "        return _actual_df.collect(), _expected_df.collect()",
            "    finally:",
            "        _projected.unpersist()",
            "",
            "from pbt.util import compare_collected",
            "_actual, _expected = _run_p46()",
            "_ok, _msg = compare_collected(_actual, _expected)",
            "assert _ok, f'groupBy countDistinct listing violated: {_msg}'",
        ])
        return lines