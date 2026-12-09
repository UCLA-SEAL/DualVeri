class AvgNullIffNoPartitionAvg(AggProperty):
    min_version = "3.4"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.avg({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.avg({val}).alias('_partition_avg'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_partition_avg')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} is None) == ({q_local} == 0), "
            f"f'violated: global={{repr({q_global})}}, compact_non_null_partition_avg_count={{repr({q_local})}}'"
        ]