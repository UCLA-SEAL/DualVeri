class CountEvenFilterVsAggregate(HOEPair):
    element_type = 'int'
    result_kind = 'int'

    def emit_lhs(self):
        return (
            f"F.size(F.filter({ARR}, "
            f"lambda _x: _x.isNotNull() & ((_x % F.lit(2)) == F.lit(0))))"
        )

    def emit_rhs(self):
        return (
            f"F.aggregate({ARR}, F.lit(0), "
            f"lambda _acc, _x: _acc + F.when("
            f"_x.isNotNull() & ((_x % F.lit(2)) == F.lit(0)), "
            f"F.lit(1)).otherwise(F.lit(0)))"
        )