class GroupByBoolAndMatchesInputConjunction(OperatorSpec):
    op_name = "groupBy.bool_and"
    min_version = "3.5"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory
        key_expr = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        val_expr = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        self._key = key_expr.emit_code()
        self._val = val_expr.emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        key_code = getattr(self, "_key", "F.lit(True)")
        val_code = getattr(self, "_val", "F.lit(True)")
        return [
            f"_key = {key_code}",
            f"_val = {val_code}",
            "",
            "def _run_observed():",
            *indented,
            f"    _base = {sink}.select(",
            "        _key.cast('boolean').alias('__p92_key'),",
            "        _val.cast('boolean').alias('__p92_val')",
            "    ).cache()",
            "    try:",
            "        _input = _base.collect()",
            "        _actual = _base.groupBy(F.col('__p92_key')).agg(",
            "            F.bool_and(F.col('__p92_val')).alias('__p92_and')",
            "        ).collect()",
            "        return _input, _actual",
            "    finally:",
            "        _base.unpersist()",
            "",
            "_input, _actual = _run_observed()",
            "",
            "_expected_vals = {}",
            "for _row in _input:",
            "    _k = _row[0]",
            "    _v = _row[1]",
            "    _expected_vals.setdefault(_k, [])",
            "    if _v is not None:",
            "        _expected_vals[_k].append(bool(_v))",
            "",
            "_expected = {}",
            "for _k, _vals in _expected_vals.items():",
            "    _expected[_k] = None if len(_vals) == 0 else all(_vals)",
            "",
            "_seen = {}",
            "for _row in _actual:",
            "    _k = _row[0]",
            "    _v = _row[1]",
            "    assert _k not in _seen, (",
            "        f'groupBy.bool_and listing violated: duplicate output key {_k!r}'",
            "    )",
            "    _seen[_k] = _v",
            "",
            "assert len(_seen) == len(_expected), (",
            "    f'groupBy.bool_and listing violated: expected {len(_expected)} groups, got {len(_seen)}; '",
            "    f'expected={_expected!r}, actual={_seen!r}'",
            ")",
            "assert _seen == _expected, (",
            "    f'groupBy.bool_and listing violated: expected conjunctions {_expected!r}, got {_seen!r}'",
            ")",
        ]