class SizeArrayUnionSingletonCommutative(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_union(F.array(F.lit(0)), {ARR}))"

    def emit_rhs(self):
        return f"F.size(F.array_union({ARR}, F.array(F.lit(0))))"