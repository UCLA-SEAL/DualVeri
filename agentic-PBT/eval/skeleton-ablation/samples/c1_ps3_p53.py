class MinBySelfNullIffPartitionMinBysEmpty(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.min_by({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.min_by({val}, {val}).alias('_m'))"
            f".agg(F.coalesce("
            f"F.array_size(F.array_compact(F.collect_list(F.col('_m')))), "
            f"F.lit(0)).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_lhs_null = ({q_global} is None)",
            f"_rhs_empty = ({q_local} == 0)",
            f"assert _lhs_null == _rhs_empty, "
            f"f'violated: global_min_by={{repr({q_global})}}, "
            f"nonnull_partition_min_by_count={{repr({q_local})}}'",
        ]