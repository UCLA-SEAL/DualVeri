class CacheRowsEqual(OperatorSpec):
    op_name = "cache"
    is_binary = False

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_q():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_r():",
            *indented,
            f"    _cached = {sink}.cache()",
            "    try:",
            "        return _cached.collect()",
            "    finally:",
            "        _cached.unpersist(blocking=True)",
            "",
            "from pbt.util import compare_collected",
            "_q = _run_q()",
            "_r = _run_r()",
            "assert len(_r) == len(_q), (",
            "    f'cache listing violated: count {len(_r)} != {len(_q)}')",
            "_ok, _msg = compare_collected(_r, _q)",
            "assert _ok, f'cache listing violated: {_msg}'",
        ]