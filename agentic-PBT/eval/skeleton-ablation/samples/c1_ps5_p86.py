class TransformIdentityRowsEqual(OperatorSpec):
    op_name = "transform"
    min_version = "3.0"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _identity_transform(_df):",
            "    return _df",
            "",
            "def _run_both():",
            *indented,
            f"    _base = {sink}.cache()",
            "    try:",
            "        _q = _base.collect()",
            "        _r = _base.transform(_identity_transform).collect()",
            "    finally:",
            "        _base.unpersist()",
            "    return _q, _r",
            "",
            "from pbt.util import compare_collected",
            "_q, _r = _run_both()",
            "assert len(_r) == len(_q), f'transform identity listing violated: count {len(_r)} != {len(_q)}'",
            "_ok, _msg = compare_collected(_q, _r)",
            "assert _ok, f'transform identity listing violated: {_msg}'",
        ]