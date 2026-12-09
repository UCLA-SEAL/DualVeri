class ArrayMinSortInvariant(HOEPair):
    """array_min(array_sort(arr)) ≡ array_min(arr)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_min(F.array_sort({ARR}))"

    def emit_rhs(self):
        return f"F.array_min({ARR})"