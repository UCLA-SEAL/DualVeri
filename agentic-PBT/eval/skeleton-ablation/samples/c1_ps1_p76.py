class SizeArrayExceptNegativesVsDistinctNonNegativeOrNullFilter(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.array_except({ARR}, F.filter({ARR}, lambda _x: (_x.isNotNull()) & (_x < F.lit(0)))))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct(F.filter({ARR}, lambda _x: (_x.isNull()) | (_x >= F.lit(0)))))"