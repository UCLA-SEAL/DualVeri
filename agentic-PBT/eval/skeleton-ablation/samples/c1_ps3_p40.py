class MedianNullIffNoPartitionMedian(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.median({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.median({val}).alias('_pm'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_pm')))).alias('_n'))"
            f".collect()[0]._n"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_no_partition_median = ({q_local} is None or {q_local} == 0)",
            f"assert (({q_global} is None) == _no_partition_median), "
            f"f'violated: global_median={{repr({q_global})}}, compact_partition_median_count={{repr({q_local})}}'",
        ]