class ArrayIntersectSelfVsDistinctSize(HOEPair):
    """size(array_intersect(arr, arr)) ≡ size(array_distinct(arr))"""
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_intersect({ARR}, {ARR}))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct({ARR}))"