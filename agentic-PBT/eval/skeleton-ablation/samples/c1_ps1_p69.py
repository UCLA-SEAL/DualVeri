class SizeIntersectReverseVsDistinct(HOEPair):
    """size(array_intersect(arr, reverse(arr))) ≡ size(array_distinct(arr))"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.array_intersect({ARR}, F.reverse({ARR})))"

    def emit_rhs(self):
        return f"F.size(F.array_distinct({ARR}))"