class P45(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_avgy({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_avgy({val}, {val}).alias('_p'))"
            f".agg(F.coalesce("
            f"F.array_size(F.array_compact(F.collect_list(F.col('_p')))), "
            f"F.lit(0)).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert (({q_global} is None) == ({q_local} == 0)), "
            f"f'violated: global={{repr({q_global})}}, non_null_partition_results={{repr({q_local})}}'"
        ]