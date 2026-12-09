class UnionRowsBagUnion(OperatorSpec):
    op_name = "union"
    is_binary = True

    def emit_listing_check(self, sink, indented, q2_expr=""):
        return [
            "def _run_left():",
            *indented,
            f"    return {sink}.collect()",
            "",
            "def _run_right():",
            *indented,
            f"    return ({q2_expr}).collect()",
            "",
            "def _run_union():",
            *indented,
            f"    return {sink}.union({q2_expr}).collect()",
            "",
            "from pbt.util import compare_collected",
            "_left = _run_left()",
            "_right = _run_right()",
            "_actual = _run_union()",
            "_expected = _left + _right",
            "assert len(_actual) == len(_expected), (",
            "    f'union listing violated: count {len(_actual)} != expected {len(_expected)}'",
            ")",
            "_ok, _msg = compare_collected(_actual, _expected)",
            "assert _ok, f'union listing violated: {_msg}'",
        ]