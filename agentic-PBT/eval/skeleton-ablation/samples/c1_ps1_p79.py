class ArrayPositionZeroFlattenSingletonTransform(HOEPair):
    """array_position(flatten(transform(arr, x→array(x))), 0) ≡ array_position(arr, 0)"""
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.array_position(F.flatten(F.transform({ARR}, lambda _x: F.array(_x))), 0)"

    def emit_rhs(self):
        return f"F.array_position({ARR}, 0)"