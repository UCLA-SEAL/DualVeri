class RegrSyyGeqPartitionMax(AggProperty):
    min_version = "3.5.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_syy({val}, {val2}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_syy({val}, {val2}).alias('_syy'))"
            f".agg(F.max(F.col('_syy')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_tol = max(1e-6, 1e-6 * max(abs({q_global}) if {q_global} is not None else 0.0, "
            f"abs({q_local}) if {q_local} is not None else 0.0))",
            f"assert ({q_global} is None and {q_local} is None) or "
            f"({q_global} is not None and {q_local} is not None and {q_global} + _tol >= {q_local}), "
            f"f'violated: global={{repr({q_global})}}, local_max={{repr({q_local})}}, tol={{repr(_tol)}}'",
        ]