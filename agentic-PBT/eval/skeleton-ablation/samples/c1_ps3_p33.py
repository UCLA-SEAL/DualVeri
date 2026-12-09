class CountIfPositiveZeroIffPartitionMaxZero(AggProperty):
    min_version = "3.0"
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.count_if({val} > F.lit(0)).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"({sink}.groupBy([{key}])"
            f".agg(F.count_if({val} > F.lit(0)).alias('_c'))"
            f".agg(F.max(F.col('_c')).alias('_r'))"
            f".collect()[0]._r or 0)"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} == 0) == ({q_local} == 0), "
            f"f'violated: global={{repr({q_global})}}, local_max={{repr({q_local})}}'"
        ]