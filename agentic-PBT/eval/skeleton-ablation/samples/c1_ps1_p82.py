class ArrayMaxSortInvariant(HOEPair):
    """array_max(array_sort(arr)) ≡ array_max(arr)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_max(F.array_sort({ARR}))"

    def emit_rhs(self):
        return f"F.array_max({ARR})"