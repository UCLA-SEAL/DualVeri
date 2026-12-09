class P34(AggProperty):
    min_version = "3.4"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.stddev_pop({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.stddev_pop({val}).alias('_sd'))"
            f".agg(F.array_compact(F.collect_list(F.col('_sd'))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_local_arr = {q_local}",
            f"_local_empty = (_local_arr is None) or (len(_local_arr) == 0)",
            f"_global_null = ({q_global} is None)",
            f"assert _global_null == _local_empty, "
            f"f'violated: global={{repr({q_global})}}, compacted_per_key_stddevs={{repr(_local_arr)}}'",
        ]