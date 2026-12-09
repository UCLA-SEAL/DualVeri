class SizeZipWithSelf(HOEPair):
    """size(zip_with(arr, arr, (x, y) -> ...)) ≡ size(arr)"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.zip_with({ARR}, {ARR}, lambda _x, _y: F.lit(1)))"

    def emit_rhs(self):
        return f"F.size({ARR})"