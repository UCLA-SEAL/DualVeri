class ArrayMinNonNullFilterInvariant(HOEPair):
    """array_min(filter(arr, x -> x is not null)) ≡ array_min(arr)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_min(F.filter({ARR}, lambda _x: _x.isNotNull()))"

    def emit_rhs(self):
        return f"F.array_min({ARR})"