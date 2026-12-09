class SkewnessDefinedPartitionImpliesGlobalDefined(AggProperty):
    min_version = "1.6"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.skewness({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"({sink}.groupBy([{key}])"
            f".agg(F.skewness({val}).alias('_s'))"
            f".where(F.col('_s').isNotNull())"
            f".limit(1)"
            f".count() > 0)"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert (not {q_local}) or ({q_global} is not None), "
            f"f'violated: per-key skewness defined but global skewness is null; "
            f"global={{repr({q_global})}}, local_any_defined={{repr({q_local})}}'"
        ]