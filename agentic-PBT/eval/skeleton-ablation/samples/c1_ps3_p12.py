class MaxBySelfEqualsPartitionMaxBySelf(AggProperty):
    min_version = "3.3.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.max_by({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.max_by({val}, {val}).alias('_m'))"
            f".agg(F.max_by(F.col('_m'), F.col('_m')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert {q_global} == {q_local}, "
            f"f'violated: global={{repr({q_global})}} local={{repr({q_local})}}'"
        ]