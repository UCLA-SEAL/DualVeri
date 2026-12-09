class SizeZipWithNonNullFilterRightVsSize(HOEPair):
    """size(zip_with(arr, filter(arr, x -> x is not null), (x, _) -> x)) ≡ size(arr)"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.zip_with({ARR}, F.filter({ARR}, lambda _x: _x.isNotNull()), lambda _x, _y: _x))"

    def emit_rhs(self):
        return f"F.size({ARR})"