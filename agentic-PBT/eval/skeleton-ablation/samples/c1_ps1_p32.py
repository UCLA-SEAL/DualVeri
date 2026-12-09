class ArrayContainsZeroSortInvariant(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.coalesce(F.array_contains(F.array_sort({ARR}), 0), F.lit(False))"

    def emit_rhs(self):
        return f"F.coalesce(F.array_contains({ARR}, 0), F.lit(False))"