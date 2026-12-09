class SizeArrayDistinctIdempotent(HOEPair):
    """size(array_distinct(array_distinct(arr))) ≡ size(array_distinct(arr))"""
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_distinct(F.array_distinct({ARR})))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct({ARR}))"