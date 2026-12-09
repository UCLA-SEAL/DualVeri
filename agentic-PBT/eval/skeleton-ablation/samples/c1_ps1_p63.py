class ExistsNegativeNullAsFalseVsAggregateOr(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return (
            f"F.coalesce("
            f"F.exists({ARR}, lambda _x: _x.isNotNull() & (_x < F.lit(0))), "
            f"F.lit(False))"
        )

    def emit_rhs(self):
        return (
            f"F.coalesce("
            f"F.aggregate({ARR}, F.lit(False), "
            f"lambda _acc, _x: _acc | (_x.isNotNull() & (_x < F.lit(0)))), "
            f"F.lit(False))"
        )