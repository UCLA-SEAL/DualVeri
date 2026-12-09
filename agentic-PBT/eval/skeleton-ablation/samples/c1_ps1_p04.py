class SizeArraySort(HOEPair):
    """size(array_sort(arr)) ≡ size(arr)"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.array_sort({ARR}))"

    def emit_rhs(self):
        return f"F.size({ARR})"