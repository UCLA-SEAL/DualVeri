class ArrayMaxReverseInvariant(HOEPair):
    """array_max(reverse(arr)) ≡ array_max(arr)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_max(F.reverse({ARR}))"

    def emit_rhs(self):
        return f"F.array_max({ARR})"