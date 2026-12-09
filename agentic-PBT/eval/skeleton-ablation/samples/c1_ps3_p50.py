class TryAvgNullIffPartitionTryAvgsEmpty(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.try_avg({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.try_avg({val}).alias('_partition_try_avg'))"
            f".agg(F.coalesce("
            f"F.array_size(F.array_compact(F.collect_list(F.col('_partition_try_avg')))), "
            f"F.lit(0)"
            f").alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} is None) == ({q_local} == 0), "
            f"f'violated: global try_avg nullness={{repr({q_global} is None)}} "
            f"but non-null partition try_avg count={{repr({q_local})}}; "
            f"global={{repr({q_global})}}'"
        ]