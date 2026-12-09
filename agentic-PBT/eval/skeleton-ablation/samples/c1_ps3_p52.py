class MaxBySelfNullIffPartitionMaxBysEmpty(AggProperty):
    min_version = "4.1.1"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.max_by({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.max_by({val}, {val}).alias('_mb'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_mb')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_global_is_null = ({q_global} is None)",
            f"_local_non_null_count_is_zero = ({q_local} == 0)",
            f"assert _global_is_null == _local_non_null_count_is_zero, "
            f"f'violated: global={{repr({q_global})}}, local_non_null_count={{repr({q_local})}}'"
        ]