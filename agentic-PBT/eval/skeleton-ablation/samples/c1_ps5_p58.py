class PosexplodeArrayRowsFlattenWithPosition(OperatorSpec):
    op_name = "posexplode"
    min_version = "2.1"
    is_binary = False

    def decide_parameters(self, ctx=None, sink_name="", **kwargs):
        return self

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _pbt_quote_col(_name):",
            "    return '`' + _name.replace('`', '``') + '`'",
            "",
            "def _pbt_array_field(df):",
            "    _counts = {}",
            "    for _f in df.schema.fields:",
            "        _counts[_f.name] = _counts.get(_f.name, 0) + 1",
            "    for _i, _f in enumerate(df.schema.fields):",
            "        if isinstance(_f.dataType, ArrayType) and _counts.get(_f.name, 0) == 1:",
            "            return _i, _f.name, False",
            "    return None, None, True",
            "",
            "def _run_q():",
            *indented,
            f"    _idx, _name, _fallback = _pbt_array_field({sink})",
            f"    return {sink}.collect(), _idx, _fallback",
            "",
            "def _run_r():",
            *indented,
            f"    _idx, _name, _fallback = _pbt_array_field({sink})",
            "    if _fallback:",
            "        _arr_expr = F.array(F.lit(0), F.lit(None).cast('int'))",
            "    else:",
            "        _arr_expr = F.col(_pbt_quote_col(_name))",
            f"    return {sink}.select('*', F.posexplode(_arr_expr).alias('__pbt_pos', '__pbt_elem')).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q, _idx, _fallback = _run_q()",
            "_r = _run_r()",
            "_expected = []",
            "for _row in _q:",
            "    if _fallback:",
            "        _arr = [0, None]",
            "    else:",
            "        _arr = _row[_idx]",
            "    if _arr is None:",
            "        continue",
            "    for _pos, _elem in enumerate(_arr):",
            "        _expected.append(tuple(_row) + (_pos, _elem))",
            "_actual = [tuple(_row) for _row in _r]",
            "assert len(_actual) == len(_expected), (",
            "    f'posexplode listing violated: count {len(_actual)} != expected {len(_expected)}')",
            "_ok, _msg = compare_collected(_actual, _expected)",
            "assert _ok, f'posexplode listing violated: {_msg}'",
        ]