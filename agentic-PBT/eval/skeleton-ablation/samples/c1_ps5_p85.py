class MapInPandasIdentityRowsEqual(OperatorSpec):
    op_name = "mapInPandas"
    min_version = "3.0"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _identity_map_in_pandas(_pdf_iter):",
            "    for _pdf in _pdf_iter:",
            "        yield _pdf",
            "",
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    return {sink}.mapInPandas(_identity_map_in_pandas, schema={sink}.schema).collect()",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'mapInPandas identity rows-equal violated: {_msg}'",
        ]