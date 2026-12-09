class ArrayExceptEmptyVsDistinctSize(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_except({ARR}, F.array().cast('array<int>')))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct({ARR}))"