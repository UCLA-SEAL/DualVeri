class RightOuterJoinRowsMatchedOrNullExtended(OperatorSpec):
    op_name = "right_outer_join"
    is_binary = True

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        rng = getattr(ctx, "rng", None)
        if rng is None:
            import random as rng
        self._mod = rng.randint(1, 5)
        self._offset = rng.randint(0, self._mod - 1)
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        mod = getattr(self, "_mod", 3)
        offset = getattr(self, "_offset", 0)
        return [
            f"_pbt_p81_mod = {mod}",
            f"_pbt_p81_offset = {offset}",
            "",
            "def _run_p81_check():",
            *indented,
            f"    _left0 = {sink}",
            f"    _right0 = {q2_expr}",
            "    _existing = set(_left0.columns) | set(_right0.columns)",
            "    _lid = '__pbt_p81_left_id'",
            "    while _lid in _existing:",
            "        _lid = '_' + _lid",
            "    _existing.add(_lid)",
            "    _rid = '__pbt_p81_right_id'",
            "    while _rid in _existing:",
            "        _rid = '_' + _rid",
            "    _key = '__pbt_p81_join_key'",
            "    _left = _left0.withColumn(_lid, F.monotonically_increasing_id()).cache()",
            "    _right = _right0.withColumn(_rid, F.monotonically_increasing_id()).cache()",
            "    _left.count()",
            "    _right.count()",
            "    _left_key_expr = F.pmod(_left[_lid] + F.lit(_pbt_p81_offset), F.lit(_pbt_p81_mod))",
            "    _right_key_expr = F.pmod(_right[_rid], F.lit(_pbt_p81_mod))",
            "    _joined = _left.join(_right, _left_key_expr == _right_key_expr, 'right_outer')",
            "    _actual_pairs = _joined.select(",
            "        F.col(_rid).cast('long').alias('p81_right_id'),",
            "        F.col(_lid).cast('long').alias('p81_left_id')",
            "    )",
            "    _left_keys = _left.select(",
            "        F.col(_lid).cast('long').alias('p81_left_id'),",
            "        F.pmod(F.col(_lid) + F.lit(_pbt_p81_offset), F.lit(_pbt_p81_mod)).alias(_key)",
            "    )",
            "    _right_keys = _right.select(",
            "        F.col(_rid).cast('long').alias('p81_right_id'),",
            "        F.pmod(F.col(_rid), F.lit(_pbt_p81_mod)).alias(_key)",
            "    )",
            "    _matched_pairs = _right_keys.join(_left_keys, _key, 'inner').select(",
            "        'p81_right_id', 'p81_left_id'",
            "    )",
            "    _matched_keys = _left_keys.select(_key).distinct()",
            "    _unmatched_pairs = _right_keys.join(_matched_keys, _key, 'left_anti').select(",
            "        F.col('p81_right_id'),",
            "        F.lit(None).cast('long').alias('p81_left_id')",
            "    )",
            "    _expected_pairs = _matched_pairs.unionByName(_unmatched_pairs)",
            "    _actual_rows = _actual_pairs.collect()",
            "    _expected_rows = _expected_pairs.collect()",
            "    _left.unpersist()",
            "    _right.unpersist()",
            "    return _actual_rows, _expected_rows",
            "",
            "from pbt.util import compare_collected",
            "_actual, _expected = _run_p81_check()",
            "assert len(_actual) == len(_expected), (",
            "    f'right_outer join listing violated: actual row count {len(_actual)} != expected {len(_expected)}'",
            ")",
            "_ok, _msg = compare_collected(_actual, _expected)",
            "assert _ok, f'right_outer join listing violated: {_msg}'",
        ]