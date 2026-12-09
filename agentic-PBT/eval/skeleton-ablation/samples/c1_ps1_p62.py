class SizeIntersectNegativeFilterVsDistinctFilter(HOEPair):
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return (
            f"F.size(F.array_intersect("
            f"{ARR}, "
            f"F.filter({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0)))"
            f"))"
        )

    def emit_rhs(self):
        return (
            f"F.size(F.array_distinct("
            f"F.filter({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0)))"
            f"))"
        )