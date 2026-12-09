class SizeIntersectWithUnionSelfVsDistinct(HOEPair):
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_intersect({ARR}, F.array_union({ARR}, {ARR})))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct({ARR}))"