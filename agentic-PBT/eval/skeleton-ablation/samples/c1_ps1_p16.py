class SizeArraysZipReverse(HOEPair):
    """size(arrays_zip(arr, reverse(arr))) ≡ size(arr)"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.arrays_zip({ARR}, F.reverse({ARR})))"

    def emit_rhs(self):
        return f"F.size({ARR})"