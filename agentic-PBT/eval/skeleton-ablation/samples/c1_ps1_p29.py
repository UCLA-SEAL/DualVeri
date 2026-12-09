class ArrayMaxDistinctInvariant(HOEPair):
    """array_max(array_distinct(arr)) ≡ array_max(arr)"""
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.array_max(F.array_distinct({ARR}))"

    def emit_rhs(self):
        return f"F.array_max({ARR})"