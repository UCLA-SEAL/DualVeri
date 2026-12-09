class SizeArrayUnionEmptyVsDistinct(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_union({ARR}, F.expr('cast(array() as array<int>)')))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct({ARR}))"