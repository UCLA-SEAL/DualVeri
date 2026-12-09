class WindowDenseRankAddsRankRows(OperatorSpec):
    op_name = "window_dense_rank"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "from pbt.util import compare_collected",
            "",
            "def _run_check():",
            *indented,
            f"    _base = {sink}.cache()",
            "    try:",
            "        _cols = list(_base.columns)",
            "        _rank_col = '__p95_dense_rank'",
            "        while _rank_col in _cols:",
            "            _rank_col = _rank_col + '_'",
            "        _w = W.partitionBy(F.lit(0)).orderBy(F.lit(0))",
            "        _ranked = _base.withColumn(_rank_col, F.dense_rank().over(_w))",
            "        _q = _base.collect()",
            "        _r_projected = _ranked.drop(_rank_col).collect()",
            "        _r_rank_only = _ranked.select(F.col(_rank_col)).collect()",
            "        return _q, _r_projected, _r_rank_only, _rank_col",
            "    finally:",
            "        _base.unpersist()",
            "",
            "_q, _r_projected, _r_rank_only, _rank_col = _run_check()",
            "assert len(_r_projected) == len(_q), (",
            "    f'window dense_rank listing violated: projected count {len(_r_projected)} != input count {len(_q)}')",
            "assert len(_r_rank_only) == len(_q), (",
            "    f'window dense_rank listing violated: ranked count {len(_r_rank_only)} != input count {len(_q)}')",
            "_ok, _msg = compare_collected(_r_projected, _q)",
            "assert _ok, f'window dense_rank listing violated after dropping rank column: {_msg}'",
            "_ranks = [_row[_rank_col] for _row in _r_rank_only]",
            "assert all(_rank is not None and _rank >= 1 for _rank in _ranks), (",
            "    f'window dense_rank listing violated: found non-positive/null ranks {_ranks}')",
            "assert all(_rank == 1 for _rank in _ranks), (",
            "    f'window dense_rank listing violated: constant window should make every row a tie with dense rank 1, got {sorted(set(_ranks))}')",
        ]