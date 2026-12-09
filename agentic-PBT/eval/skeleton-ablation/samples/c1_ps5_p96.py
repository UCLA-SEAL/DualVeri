class WindowRankAddsGappedRankRows(OperatorSpec):
    op_name = "window_rank"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)
        if rng is not None and hasattr(rng, "randint"):
            self._part_buckets = rng.randint(1, 3)
            self._order_buckets = rng.randint(2, 5)
        else:
            self._part_buckets = 2
            self._order_buckets = 3
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _pbt_unique_name(_base, _existing):",
            "    _name = _base",
            "    _i = 0",
            "    while _name in _existing:",
            "        _i += 1",
            "        _name = f'{_base}_{_i}'",
            "    _existing.add(_name)",
            "    return _name",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    _df = {sink}",
            "    _existing = set(_df.columns)",
            "    _json_col = _pbt_unique_name('_pbt_rank_json_key', _existing)",
            "    _part_col = _pbt_unique_name('_pbt_rank_part_key', _existing)",
            "    _order_col = _pbt_unique_name('_pbt_rank_order_key', _existing)",
            "    _rank_col = _pbt_unique_name('_pbt_rank_value', _existing)",
            "    if _df.columns:",
            "        _json_expr = F.to_json(F.struct(*[F.col(_c) for _c in _df.columns]))",
            "    else:",
            "        _json_expr = F.lit('__pbt_empty_row__')",
            f"    _part_expr = F.pmod(F.hash(F.concat(F.lit('p|'), F.col(_json_col))), F.lit({self._part_buckets}))",
            f"    _order_expr = F.pmod(F.hash(F.concat(F.lit('o|'), F.col(_json_col))), F.lit({self._order_buckets}))",
            "    _df = _df.withColumn(_json_col, _json_expr)",
            "    _df = _df.withColumn(_part_col, _part_expr)",
            "    _df = _df.withColumn(_order_col, _order_expr)",
            "    _win = W.partitionBy(F.col(_part_col)).orderBy(F.col(_order_col).asc())",
            "    _df = _df.withColumn(_rank_col, F.rank().over(_win))",
            "    return (_df.select(*[F.col(_c) for _c in "
            f"{sink}.columns], F.col(_rank_col), F.col(_part_col), F.col(_order_col))"
            ".collect(), _rank_col, _part_col, _order_col)",
            "",
            "from collections import Counter, defaultdict",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r_rows, _rank_col, _part_col, _order_col = _run_r()",
            "",
            "_input_arity = len(_q[0]) if _q else (len(_r_rows[0]) - 3 if _r_rows else 0)",
            "_r_projected = [tuple(_row[:_input_arity]) for _row in _r_rows]",
            "_q_projected = [tuple(_row) for _row in _q]",
            "_ok, _msg = compare_collected(_q_projected, _r_projected)",
            "assert _ok, f'window rank listing violated: appended rank changed input bag: {_msg}'",
            "",
            "_counts_by_part_order = defaultdict(Counter)",
            "for _row in _r_rows:",
            "    _part = _row[_input_arity + 1]",
            "    _order = _row[_input_arity + 2]",
            "    _counts_by_part_order[_part][_order] += 1",
            "",
            "_expected_rank = {}",
            "for _part, _order_counts in _counts_by_part_order.items():",
            "    _rank = 1",
            "    for _order in sorted(_order_counts):",
            "        _expected_rank[(_part, _order)] = _rank",
            "        _rank += _order_counts[_order]",
            "",
            "for _row in _r_rows:",
            "    _actual_rank = _row[_input_arity]",
            "    _part = _row[_input_arity + 1]",
            "    _order = _row[_input_arity + 2]",
            "    _want_rank = _expected_rank[(_part, _order)]",
            "    assert _actual_rank == _want_rank, (",
            "        f'window rank listing violated: for partition {_part!r}, order key {_order!r}, '",
            "        f'expected gapped rank {_want_rank}, got {_actual_rank}')",
        ]