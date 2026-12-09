class ArrayPositionZeroSortedVsNegativeCount(HOEPair):
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_position(F.array_sort({ARR}), 0)"

    def emit_rhs(self):
        return (
            f"F.when({ARR}.isNull(), F.lit(None).cast('long')).otherwise("
            f"F.when("
            f"F.coalesce(F.array_contains({ARR}, 0), F.lit(False)), "
            f"(F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0)))) + F.lit(1)).cast('long')"
            f").otherwise(F.lit(0).cast('long'))"
            f")"
        )