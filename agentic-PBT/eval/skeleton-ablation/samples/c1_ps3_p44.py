class SumDistinctNullIffPartitionSumDistinctsEmpty(AggProperty):
    min_version = "3.2"
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.sum_distinct({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.sum_distinct({val}).alias('_s'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_s')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} is None) == ({q_local} == 0), "
            f"f'violated: global={{repr({q_global})}}, compact_partition_sum_count={{repr({q_local})}}'"
        ]