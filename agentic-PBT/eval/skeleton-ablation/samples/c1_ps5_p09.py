class WithColumnAddsColumnRowsSuperset(OperatorSpec):
    op_name = "withColumn"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        try:
            from generator.expr.factory import ExprFactory
            expr = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
            self._expr = expr.emit_code()
        except Exception:
            self._expr = "F.lit(True)"
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        _expr = getattr(self, "_expr", "F.lit(True)")
        return [
            f"_p09_expr = {_expr}",
            "",
            "def _run_pair():",
            *indented,
            f"    _p09_base = {sink}.cache()",
            "    _p09_added = None",
            "    try:",
            "        _p09_q = _p09_base.collect()",
            "        _p09_name = '__p09_withColumn_added__'",
            "        _p09_existing = set(_p09_base.columns)",
            "        _p09_i = 0",
            "        while _p09_name in _p09_existing:",
            "            _p09_i += 1",
            "            _p09_name = f'__p09_withColumn_added__{_p09_i}'",
            "        _p09_added = _p09_base.withColumn(_p09_name, _p09_expr).cache()",
            "        _p09_added.collect()",
            "        _p09_r = _p09_added.drop(_p09_name).collect()",
            "    finally:",
            "        if _p09_added is not None:",
            "            _p09_added.unpersist()",
            "        _p09_base.unpersist()",
            "    return _p09_q, _p09_r",
            "",
            "from pbt.util import compare_collected",
            "_q, _r = _run_pair()",
            "assert len(_r) == len(_q), f'withColumn listing violated: count {len(_r)} != {len(_q)}'",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'withColumn listing violated: {_msg}'",
        ]