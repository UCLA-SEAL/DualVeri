class GlobalAggProductMatchesInputProduct(OperatorSpec):
    op_name = "agg_product"
    min_version = "3.2"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        from generator.expr.factory import ExprFactory

        null_pred = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])
        neg_pred = ExprFactory(["bool"]).get_expr(ctx=ctx, from_tables=[sink_name])

        self._null_pred = null_pred.emit_code()
        self._neg_pred = neg_pred.emit_code()
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            f"_p90_null_pred = {self._null_pred}",
            f"_p90_neg_pred = {self._neg_pred}",
            "_p90_col = (",
            "    F.when(_p90_null_pred, F.lit(None).cast('long'))",
            "     .when(_p90_neg_pred, F.lit(-1).cast('long'))",
            "     .otherwise(F.lit(1).cast('long'))",
            ")",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.select(_p90_col.alias('__p90_v')).collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.agg(F.product(_p90_col).alias('__p90_prod')).collect()",
            "",
            "_p90_q = _run_q()",
            "_p90_r = _run_r()",
            "",
            "assert len(_p90_r) == 1, (",
            "    f'agg product violated: expected exactly one output row, got {len(_p90_r)}'",
            ")",
            "",
            "_p90_seen_non_null = False",
            "_p90_expected = 1",
            "for _p90_row in _p90_q:",
            "    _p90_v = _p90_row[0]",
            "    if _p90_v is not None:",
            "        _p90_seen_non_null = True",
            "        _p90_expected *= _p90_v",
            "",
            "if not _p90_seen_non_null:",
            "    _p90_expected = None",
            "",
            "_p90_actual = _p90_r[0][0]",
            "assert _p90_actual == _p90_expected, (",
            "    f'agg product violated: expected product {_p90_expected!r} from '",
            "    f'{len(_p90_q)} input rows, got {_p90_actual!r}; input values={_p90_q!r}'",
            ")",
        ]