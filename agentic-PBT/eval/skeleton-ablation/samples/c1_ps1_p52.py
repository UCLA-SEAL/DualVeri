class SizeArrayRepeatNegativeFilterCount(HOEPair):
    """size(array_repeat(0, size(filter(arr, x→x is not null and x<0)))) ≡ size(filter(arr, x→x is not null and x<0))"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return (
            f"F.size(F.array_repeat("
            f"F.lit(0), "
            f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0))))"
            f"))"
        )

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0))))"