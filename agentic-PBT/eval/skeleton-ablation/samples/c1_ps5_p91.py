class P91GlobalAggCountNonNullMatchesInputNonNullMultiplicity(OperatorSpec):
    op_name = "global_agg_count"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        self._col_index = 0
        try:
            import random
            schema = None
            if ctx is not None:
                if hasattr(ctx, "schema_for"):
                    schema = ctx.schema_for(sink_name)
                elif hasattr(ctx, "schemas"):
                    schemas = getattr(ctx, "schemas")
                    if hasattr(schemas, "get"):
                        schema = schemas.get(sink_name)
                elif hasattr(ctx, "tables"):
                    tables = getattr(ctx, "tables")
                    if hasattr(tables, "get"):
                        table = tables.get(sink_name)
                        schema = getattr(table, "schema", None)

            if schema is not None:
                if hasattr(schema, "fields"):
                    ncols = len(schema.fields)
                else:
                    ncols = len(schema)
                if ncols > 0:
                    self._col_index = random.randrange(ncols)
        except Exception:
            self._col_index = 0
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_p91():",
            *indented,
            f"    _df = {sink}",
            "    _ncols = len(_df.columns)",
            "    if _ncols == 0:",
            "        return None, [], []",
            f"    _col_index = {int(getattr(self, '_col_index', 0))} % _ncols",
            "    _unique_cols = [f'__p91_src_{_i}' for _i in range(_ncols)]",
            "    _val_df = (",
            "        _df.toDF(*_unique_cols)",
            "           .select(F.col(_unique_cols[_col_index]).alias('__p91_count_col'))",
            "           .cache()",
            "    )",
            "    try:",
            "        _input_rows = _val_df.collect()",
            "        _agg_rows = _val_df.agg(",
            "            F.count(F.col('__p91_count_col')).alias('__p91_cnt')",
            "        ).collect()",
            "    finally:",
            "        _val_df.unpersist()",
            "    return _col_index, _input_rows, _agg_rows",
            "",
            "_p91_col_index, _p91_input_rows, _p91_agg_rows = _run_p91()",
            "if _p91_col_index is not None:",
            "    assert len(_p91_agg_rows) == 1, (",
            "        f'global agg count violated: expected exactly one output row, '",
            "        f'got {len(_p91_agg_rows)}')",
            "    assert len(_p91_agg_rows[0]) == 1, (",
            "        f'global agg count violated: expected exactly one output value, '",
            "        f'got row of length {len(_p91_agg_rows[0])}')",
            "    _p91_expected = sum(1 for _r in _p91_input_rows if _r[0] is not None)",
            "    _p91_actual = _p91_agg_rows[0][0]",
            "    assert _p91_actual == _p91_expected, (",
            "        f'global agg count violated for column index {_p91_col_index}: '",
            "        f'count(col)={_p91_actual}, expected non-null multiplicity '",
            "        f'{_p91_expected}')",
        ]