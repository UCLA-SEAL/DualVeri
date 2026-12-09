class CountNonNullFilterVsAggregate(HOEPair):
    """size(filter(arr, x -> x is not null)) ≡ aggregate(arr, 0, count non-null elements)"""
    element_type = 'any'
    result_kind = 'int'

    def emit_lhs(self):
        return f"F.size(F.filter({ARR}, lambda _x: _x.isNotNull()))"

    def emit_rhs(self):
        return (
            f"F.aggregate("
            f"{ARR}, "
            f"F.lit(0), "
            f"lambda _acc, _x: _acc + F.when(_x.isNull(), F.lit(0)).otherwise(F.lit(1))"
            f")"
        )