class GroupByCountNonNullMatchesInputNonNullMultiplicity(OperatorSpec):
    op_name = "groupBy_count"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory

        self._key_expr = ExprFactory(["string"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        self._count_expr = ExprFactory(["string"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _key_expr = getattr(self, "_key_expr", "F.lit(0)")
        _count_expr = getattr(self, "_count_expr", "F.lit(None).cast('string')")

        return [
            f"_p68_key_expr = ({_key_expr}).cast('string')",
            f"_p68_count_expr = ({_count_expr})",
            "_p68_key_name = '__p68_group_key__'",
            "_p68_val_name = '__p68_counted_value__'",
            "_p68_count_name = '__p68_non_null_count__'",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.select(",
            "        _p68_key_expr.alias(_p68_key_name),",
            "        _p68_count_expr.alias(_p68_val_name)",
            "    ).collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.groupBy(",
            "        _p68_key_expr.alias(_p68_key_name)",
            "    ).agg(",
            "        F.count(_p68_count_expr).alias(_p68_count_name)",
            "    ).collect()",
            "",
            "_p68_input = _run_q()",
            "_p68_output = _run_r()",
            "",
            "_p68_expected = {}",
            "for _p68_row in _p68_input:",
            "    _p68_k = _p68_row[_p68_key_name]",
            "    if _p68_k not in _p68_expected:",
            "        _p68_expected[_p68_k] = 0",
            "    if _p68_row[_p68_val_name] is not None:",
            "        _p68_expected[_p68_k] += 1",
            "",
            "_p68_actual = {}",
            "_p68_dupes = []",
            "for _p68_row in _p68_output:",
            "    _p68_k = _p68_row[_p68_key_name]",
            "    if _p68_k in _p68_actual:",
            "        _p68_dupes.append(_p68_k)",
            "    _p68_actual[_p68_k] = int(_p68_row[_p68_count_name])",
            "",
            "assert not _p68_dupes, (",
            "    f'groupBy count listing violated: duplicate output keys {_p68_dupes!r}'",
            ")",
            "_p68_missing = set(_p68_expected) - set(_p68_actual)",
            "_p68_extra = set(_p68_actual) - set(_p68_expected)",
            "assert not _p68_missing and not _p68_extra, (",
            "    'groupBy count listing violated: expected one output row per distinct key; '",
            "    f'missing={_p68_missing!r}, extra={_p68_extra!r}, '",
            "    f'expected={_p68_expected!r}, actual={_p68_actual!r}'",
            ")",
            "_p68_bad = {",
            "    _p68_k: (_p68_expected[_p68_k], _p68_actual[_p68_k])",
            "    for _p68_k in _p68_expected",
            "    if _p68_expected[_p68_k] != _p68_actual[_p68_k]",
            "}",
            "assert not _p68_bad, (",
            "    'groupBy count listing violated: non-null multiplicities differ; '",
            "    f'mismatches={_p68_bad!r}, expected={_p68_expected!r}, actual={_p68_actual!r}'",
            ")",
        ]