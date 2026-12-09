class CrosstabCountsMatchInputPairMultiplicity(OperatorSpec):
    op_name = "crosstab"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        rng = getattr(ctx, "rng", None) or getattr(ctx, "random", None)

        def draw():
            if rng is not None and hasattr(rng, "randrange"):
                return rng.randrange(0, 2**31 - 1)
            if rng is not None and hasattr(rng, "randint"):
                return rng.randint(0, 2**31 - 2)
            return 0

        self._idx1 = draw()
        self._idx2 = draw()
        if self._idx1 == self._idx2:
            self._idx2 += 1
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        idx1 = getattr(self, "_idx1", 0)
        idx2 = getattr(self, "_idx2", 1)

        return [
            f"_pbt_ct_idx1 = {idx1}",
            f"_pbt_ct_idx2 = {idx2}",
            "_pbt_ct_type_names = {",
            "    'BooleanType',",
            "    'ByteType', 'ShortType', 'IntegerType', 'LongType',",
            "    'FloatType', 'DoubleType', 'DecimalType',",
            "    'StringType', 'CharType', 'VarcharType',",
            "    'DateType', 'TimestampType', 'TimestampNTZType',",
            "}",
            "",
            "def _pbt_ct_is_eligible(_field):",
            "    return type(_field.dataType).__name__ in _pbt_ct_type_names",
            "",
            "def _pbt_ct_clean(_name):",
            "    return F.when(",
            "        F.col(_name).isNull(),",
            "        F.lit('null')",
            "    ).otherwise(",
            "        F.regexp_replace(F.col(_name).cast('string'), '`', '')",
            "    )",
            "",
            "def _run_q():",
            *indented,
            f"    _raw_df = {sink}",
            "    _eligible = [",
            "        (_i, _f) for _i, _f in enumerate(_raw_df.schema.fields)",
            "        if _pbt_ct_is_eligible(_f)",
            "    ]",
            "    if not _eligible:",
            "        return None",
            "    _renamed_cols = [f'__pbt_ct_in_{_i}' for _i in range(len(_raw_df.schema.fields))]",
            "    _df = _raw_df.toDF(*_renamed_cols)",
            "    _pos1 = _eligible[_pbt_ct_idx1 % len(_eligible)][0]",
            "    _pos2 = _eligible[_pbt_ct_idx2 % len(_eligible)][0]",
            "    return _df.select(",
            "        F.col(_renamed_cols[_pos1]).alias('__pbt_ct_c1'),",
            "        F.col(_renamed_cols[_pos2]).alias('__pbt_ct_c2'),",
            "    )",
            "",
            "_base = _run_q()",
            "if _base is not None:",
            "    _base = _base.cache()",
            "    _base.count()",
            "    try:",
            "        _ct_df = _base.stat.crosstab('__pbt_ct_c1', '__pbt_ct_c2')",
            "        _ct_cols = _ct_df.columns",
            "        _ct_rows = _ct_df.collect()",
            "",
            "        _expected_rows = (",
            "            _base.select(",
            "                _pbt_ct_clean('__pbt_ct_c1').alias('__pbt_ct_row'),",
            "                _pbt_ct_clean('__pbt_ct_c2').alias('__pbt_ct_col'),",
            "            )",
            "            .groupBy('__pbt_ct_row', '__pbt_ct_col')",
            "            .count()",
            "            .collect()",
            "        )",
            "        _expected = {",
            "            (_r['__pbt_ct_row'], _r['__pbt_ct_col']): int(_r['count'])",
            "            for _r in _expected_rows",
            "        }",
            "",
            "        _actual = {}",
            "        if _ct_cols:",
            "            for _row in _ct_rows:",
            "                _row_key = _row[0]",
            "                for _pos, _col_key in enumerate(_ct_cols[1:], start=1):",
            "                    _v = _row[_pos]",
            "                    if _v is None:",
            "                        _v = 0",
            "                    _key = (_row_key, _col_key)",
            "                    _actual[_key] = _actual.get(_key, 0) + int(_v)",
            "",
            "        for _key, _exp_count in _expected.items():",
            "            _act_count = _actual.get(_key, 0)",
            "            assert _act_count == _exp_count, (",
            "                f'crosstab counts violated for pair {_key}: '",
            "                f'actual {_act_count}, expected {_exp_count}'",
            "            )",
            "",
            "        for _key, _act_count in _actual.items():",
            "            if _act_count != 0:",
            "                _exp_count = _expected.get(_key, 0)",
            "                assert _act_count == _exp_count, (",
            "                    f'crosstab counts violated for pair {_key}: '",
            "                    f'actual {_act_count}, expected {_exp_count}'",
            "                )",
            "    finally:",
            "        _base.unpersist()",
        ]