class ArrayPositionZeroDoubleReverse(HOEPair):
    """array_position(reverse(reverse(arr)), 0) ≡ array_position(arr, 0)"""
    min_version = "3.1"
    element_type = "int"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.array_position(F.reverse(F.reverse({ARR})), 0)"

    def emit_rhs(self):
        return f"F.array_position({ARR}, 0)"