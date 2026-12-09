class SizeFlattenSingletonRepeatTransform(HOEPair):
    """size(flatten(transform(arr, x -> array_repeat(x, 1)))) ≡ size(arr)"""
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.flatten(F.transform({ARR}, lambda _x: F.array_repeat(_x, 1))))"

    def emit_rhs(self):
        return f"F.size({ARR})"