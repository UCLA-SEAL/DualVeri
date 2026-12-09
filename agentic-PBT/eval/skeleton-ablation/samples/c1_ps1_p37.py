class SizeFilterSortNegative(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter(F.array_sort({ARR}), lambda _x: _x < F.lit(0)))"

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x < F.lit(0)))"