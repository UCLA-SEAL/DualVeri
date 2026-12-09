class P99(HOEPair):
    element_type = 'int'
    result_kind = 'bool'

    def emit_lhs(self):
        return f"F.forall(F.coalesce({ARR}, F.array()), lambda _x: _x.isNull() | (_x != F.lit(0)))"

    def emit_rhs(self):
        return f"~F.array_contains(F.transform(F.coalesce({ARR}, F.array()), lambda _x: F.coalesce(_x, F.lit(1))), F.lit(0))"