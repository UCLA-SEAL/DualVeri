class GroupByProductMatchesInputProduct(OperatorSpec):
    op_name = "groupBy_product"
    min_version = "3.2"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory

        self._key = ExprFactory(["int"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        self._val = ExprFactory(["int"]).get_expr(
            ctx=ctx, from_tables=[sink_name]
        ).emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_pbt_key_expr = {self._key}",
            f"_pbt_val_expr = {self._val}",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}",
            "",
            "import math",
            "",
            "_base = _run_q()",
            "_projected = _base.select(",
            "    _pbt_key_expr.alias('__pbt_key'),",
            "    _pbt_val_expr.cast('double').alias('__pbt_val')",
            ").cache()",
            "_ = _projected.count()",
            "",
            "_input_rows = _projected.collect()",
            "_actual_rows = _projected.groupBy(F.col('__pbt_key')).agg(",
            "    F.product(F.col('__pbt_val')).alias('__pbt_product')",
            ").collect()",
            "",
            "_expected = {}",
            "for _row in _input_rows:",
            "    _k = _row['__pbt_key']",
            "    _v = _row['__pbt_val']",
            "    if _k not in _expected:",
            "        _expected[_k] = None",
            "    if _v is not None:",
            "        if _expected[_k] is None:",
            "            _expected[_k] = 1.0",
            "        _expected[_k] *= float(_v)",
            "",
            "_actual = {}",
            "for _row in _actual_rows:",
            "    _k = _row['__pbt_key']",
            "    assert _k not in _actual, 'groupBy_product listing violated: duplicate output key'",
            "    _actual[_k] = _row['__pbt_product']",
            "",
            "assert len(_actual) == len(_expected), (",
            "    f'groupBy_product listing violated: output key count {len(_actual)} '",
            "    f'!= distinct input key count {len(_expected)}'",
            ")",
            "assert set(_actual.keys()) == set(_expected.keys()), (",
            "    f'groupBy_product listing violated: output keys {set(_actual.keys())} '",
            "    f'!= expected keys {set(_expected.keys())}'",
            ")",
            "",
            "def _pbt_same_product(_a, _b):",
            "    if _a is None or _b is None:",
            "        return _a is None and _b is None",
            "    _a = float(_a)",
            "    _b = float(_b)",
            "    if math.isnan(_a) or math.isnan(_b):",
            "        return math.isnan(_a) and math.isnan(_b)",
            "    if math.isinf(_a) or math.isinf(_b):",
            "        return _a == _b",
            "    return math.isclose(_a, _b, rel_tol=1e-9, abs_tol=1e-9)",
            "",
            "for _k, _exp in _expected.items():",
            "    _act = _actual[_k]",
            "    assert _pbt_same_product(_act, _exp), (",
            "        f'groupBy_product listing violated for key {_k!r}: '",
            "        f'actual product {_act!r} != expected product {_exp!r}'",
            "    )",
            "",
            "_projected.unpersist()",
        ]