class P95(HOEPair):
    """size(filter(arr, x -> x is not null and x >= 0)) ≡ aggregate count of same predicate"""
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return (
            f"F.size(F.filter({ARR}, "
            f"lambda _x: _x.isNotNull() & (_x >= F.lit(0))))"
        )

    def emit_rhs(self):
        return (
            f"F.aggregate({ARR}, F.lit(0), "
            f"lambda _acc, _x: _acc + "
            f"F.when(_x.isNotNull() & (_x >= F.lit(0)), F.lit(1)).otherwise(F.lit(0)))"
        )