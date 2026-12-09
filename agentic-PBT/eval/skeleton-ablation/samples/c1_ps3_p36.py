class CountDistinctZeroIffPartitionMaxZero(AggProperty):
    min_version = "4.1.1"
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.count_distinct({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.count_distinct({val}).alias('_cd'))"
            f".agg(F.coalesce(F.max(F.col('_cd')), F.lit(0)).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} == 0) == ({q_local} == 0), "
            f"f'violated: global count_distinct zero iff per-key max zero; "
            f"global={{repr({q_global})}}, local={{repr({q_local})}}'"
        ]