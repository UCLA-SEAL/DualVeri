class P09(HOEPair):
    """size(array_except(arr, arr)) ≡ 0 for non-null arrays"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.when({ARR}.isNull(), F.lit(0)).otherwise(F.size(F.array_except({ARR}, {ARR})))"

    def emit_rhs(self):
        return "F.lit(0)"