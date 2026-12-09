class P60(AggProperty):
    min_version = "3.5"

    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = []

    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_r2({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_r2({val}, {val}).alias('_r'))"
            f".agg(F.array_max(F.array_compact(F.collect_list(F.col('_r')))).alias('_m'))"
            f".collect()[0]._m"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert {q_local} is None or ({q_global} is not None and "
            f"abs(float({q_global}) - float({q_local})) <= "
            f"(1e-6 + 1e-6 * max(abs(float({q_global})), abs(float({q_local}))))), "
            f"f'violated: global={{{q_global}!r}} local={{{q_local}!r}}'"
        ]