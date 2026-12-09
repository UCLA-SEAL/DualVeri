class FirstIgnoreNullsNullIffPartitionFirstsEmpty(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.first({val}, ignorenulls=True).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.first({val}, ignorenulls=True).alias('_pf'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_pf')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} is None) == ({q_local} == 0), "
            f"f'violated: global_first={{repr({q_global})}}, "
            f"local_non_null_partition_first_count={{repr({q_local})}}'"
        ]