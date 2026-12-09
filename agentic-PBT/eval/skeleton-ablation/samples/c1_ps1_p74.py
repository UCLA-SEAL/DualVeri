class ArrayMaxNonNullFilterInvariant(HOEPair):
    """array_max(filter(arr, x -> x is not null)) ≡ array_max(arr)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_max(F.filter({ARR}, lambda _x: _x.isNotNull()))"

    def emit_rhs(self):
        return f"F.array_max({ARR})"