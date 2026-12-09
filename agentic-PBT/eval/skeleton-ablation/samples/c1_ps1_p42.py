class ForallNonNegativeNullsAsTrueVsNonNullFilter(HOEPair):
    min_version = "3.1"
    element_type = "int"
    result_kind = "bool"

    def emit_lhs(self):
        return f"F.forall({ARR}, lambda _x: _x.isNull() | (_x >= F.lit(0)))"

    def emit_rhs(self):
        return f\"F.coalesce(F.forall(F.filter({ARR}, lambda _x: _x.isNotNull()), lambda _x: _x >= F.lit(0)), F.lit(True))\"