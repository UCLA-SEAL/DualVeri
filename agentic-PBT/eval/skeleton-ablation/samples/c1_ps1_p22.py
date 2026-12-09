class SizeSignPartitionVsNonNullFilter(HOEPair):
    """size(filter(arr, x -> x is not null and x < 0)) + size(filter(arr, x -> x is not null and x >= 0)) ≡ size(filter(arr, x -> x is not null))"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return (
            f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0))))"
            f" + "
            f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull() & (_x >= F.lit(0))))"
        )

    def emit_rhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull()))"