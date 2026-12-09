class SizeArrayExceptByDistinctIsZero(HOEPair):
    """size(array_except(arr, array_distinct(arr))) ≡ 0 for non-null arrays"""
    min_version = "3.1"
    element_type = "any"
    result_kind = "int"

    def emit_lhs(self):
        return f"F.size(F.array_except({ARR}, F.array_distinct({ARR})))"

    def emit_rhs(self):
        return f"F.when({ARR}.isNull(), F.lit(None).cast('int')).otherwise(F.lit(0))"