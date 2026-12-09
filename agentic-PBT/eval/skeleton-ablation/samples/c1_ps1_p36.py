class ArrayMinReverseInvariant(HOEPair):
    """array_min(reverse(arr)) ≡ array_min(arr)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_min(F.reverse({ARR}))"

    def emit_rhs(self):
        return f"F.array_min({ARR})"