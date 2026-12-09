class ArrayContainsZeroDistinctInvariant(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.coalesce(F.array_contains(F.array_distinct({ARR}), F.lit(0)), F.lit(False))"

    def emit_rhs(self):
        return f"F.coalesce(F.array_contains({ARR}, F.lit(0)), F.lit(False))"