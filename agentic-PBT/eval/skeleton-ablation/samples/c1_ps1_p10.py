class ArrayMinDistinctInvariant(HOEPair):
    """array_min(array_distinct(arr)) ≡ array_min(arr)"""
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.array_min(F.array_distinct({ARR}))"

    def emit_rhs(self):
        return f"F.array_min({ARR})"