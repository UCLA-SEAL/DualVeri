class PosexplodeOuterArrayRowsFlattenWithPositionPreserveNullEmpty(OperatorSpec):
    op_name = "posexplode_outer"
    min_version = "2.3"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q_and_r():",
            *indented,
            "    _src_col = '__p67_src_posexplode_outer_array_rows_flatten_id'",
            "    _variant_col = '__p67_variant_posexplode_outer_array_rows_flatten_id'",
            "    _arr_col = '__p67_arr_posexplode_outer_array_rows_flatten_value'",
            f"    _src = {sink}.withColumn(_src_col, F.monotonically_increasing_id()).select(F.col(_src_col))",
            "    _null_arr = F.lit(None).cast(ArrayType(IntegerType()))",
            "    _empty_arr = F.array().cast(ArrayType(IntegerType()))",
            "    _one_arr = F.array(F.lit(7).cast(IntegerType())).cast(ArrayType(IntegerType()))",
            "    _many_arr = F.array(F.lit(3).cast(IntegerType()), F.lit(None).cast(IntegerType()), F.lit(5).cast(IntegerType())).cast(ArrayType(IntegerType()))",
            "    _variants = F.array(_null_arr, _empty_arr, _one_arr, _many_arr)",
            "    _base = _src.select(F.col(_src_col), F.posexplode(_variants).alias(_variant_col, _arr_col))",
            "    _base = _base.cache()",
            "    try:",
            "        _input_rows = _base.select(F.col(_src_col).alias('src'), F.col(_variant_col).alias('variant'), F.col(_arr_col).alias('arr')).collect()",
            "        _output_rows = _base.select(F.col(_src_col).alias('src'), F.col(_variant_col).alias('variant'), F.posexplode_outer(F.col(_arr_col)).alias('pos', 'elem')).collect()",
            "    finally:",
            "        _base.unpersist()",
            "    return _input_rows, _output_rows",
            "",
            "from collections import Counter",
            "_q, _r = _run_q_and_r()",
            "_expected = []",
            "for _row in _q:",
            "    _src = _row['src']",
            "    _variant = _row['variant']",
            "    _arr = _row['arr']",
            "    if _arr is None or len(_arr) == 0:",
            "        _expected.append((_src, _variant, None, None))",
            "    else:",
            "        for _pos, _elem in enumerate(_arr):",
            "            _expected.append((_src, _variant, _pos, _elem))",
            "_actual = [(_row['src'], _row['variant'], _row['pos'], _row['elem']) for _row in _r]",
            "_expected_bag = Counter(_expected)",
            "_actual_bag = Counter(_actual)",
            "_missing = _expected_bag - _actual_bag",
            "_extra = _actual_bag - _expected_bag",
            "assert _actual_bag == _expected_bag, (",
            "    'posexplode_outer array listing violated: '",
            "    f'input_rows={len(_q)} expected_rows={len(_expected)} actual_rows={len(_actual)} '",
            "    f'missing={list(_missing.items())[:10]} extra={list(_extra.items())[:10]}')",
        ]