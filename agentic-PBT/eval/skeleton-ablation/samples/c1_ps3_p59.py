class P59(AggProperty):
    min_version = "3.5.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_intercept({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_intercept({val}, {val}).alias('_i'))"
            f".agg(F.min(F.col('_i')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"if {q_local} is not None:",
            f"    assert {q_global} is not None, f'violated: local defined {{repr({q_local})}} but global is None'",
            f"    _tol = 1e-6 + 1e-6 * max(abs(float({q_global})), abs(float({q_local})))",
            f"    assert abs(float({q_global}) - float({q_local})) <= _tol, "
            f"f'violated: global={{repr({q_global})}}, local={{repr({q_local})}}, tol={{_tol}}'",
        ]