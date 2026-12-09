class SizeArraysZipNonNullFilterVsSize(HOEPair):
    """size(arrays_zip(arr, filter(arr, x -> x is not null))) ≡ size(arr)"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.arrays_zip({ARR}, F.filter({ARR}, lambda _x: _x.isNotNull())))"

    def emit_rhs(self):
        return f"F.size({ARR})"