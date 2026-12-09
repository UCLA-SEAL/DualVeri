class ExistsPositiveVsArrayMaxPositive(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return (
            f"F.coalesce("
            f"F.exists({ARR}, lambda _x: _x.isNotNull() & (_x > F.lit(0))), "
            f"F.lit(False))"
        )

    def emit_rhs(self):
        return f"(F.coalesce(F.array_max({ARR}), F.lit(0)) > F.lit(0))"