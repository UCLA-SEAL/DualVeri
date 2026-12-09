class SizeZipWithReverse(HOEPair):
    """size(zip_with(arr, reverse(arr), (x, y) -> x)) ≡ size(arr)"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.zip_with({ARR}, F.reverse({ARR}), lambda _x, _y: _x))"

    def emit_rhs(self):
        return f"F.size({ARR})"