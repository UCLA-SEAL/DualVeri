class SizeArraysZipSelf(HOEPair):
    """size(arrays_zip(arr, arr)) ≡ size(arr)"""
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.arrays_zip({ARR}, {ARR}))"

    def emit_rhs(self):
        return f"F.size({ARR})"