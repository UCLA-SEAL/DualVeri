class SizeFlattenPairTransformVsDoubleFlatten(HOEPair):
    """size(flatten(transform(arr, x -> array(x, x)))) ≡ size(flatten(array(arr, arr)))"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.flatten(F.transform({ARR}, lambda _x: F.array(_x, _x))))"

    def emit_rhs(self):
        return f"F.size(F.flatten(F.array({ARR}, {ARR})))"