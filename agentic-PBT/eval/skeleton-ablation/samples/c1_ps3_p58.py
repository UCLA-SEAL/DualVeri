class RegrR2SelfDefinedPartitionMaxEqualsGlobal(AggProperty):
    min_version = "3.5.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_r2({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_r2({val}, {val}).alias('_r'))"
            f".agg(F.max(F.col('_r')).alias('_m'))"
            f".collect()[0]._m"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_local} is None) or "
            f"({q_global} is not None and "
            f"abs({q_global} - {q_local}) <= max(1e-6, 1e-6 * max(abs({q_global}), abs({q_local})))), "
            f"f'violated: global={{repr({q_global})}} local={{repr({q_local})}}'"
        ]