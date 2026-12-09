class ArrayDistinctSortSizeInvariant(HOEPair):
    """size(array_distinct(array_sort(arr))) ≡ size(array_distinct(arr))"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.array_distinct(F.array_sort({ARR})))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct({ARR}))"