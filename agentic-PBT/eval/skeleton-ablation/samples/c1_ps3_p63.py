class ModeDeterministicNullIffPartitionModesEmpty(AggProperty):
    min_version = "4.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.select(({val}).alias('_v'))"
            f".agg(F.expr('mode(_v, true)').alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.select(({key}).alias('_k'), ({val}).alias('_v'))"
            f".groupBy('_k')"
            f".agg(F.expr('mode(_v, true)').alias('_partition_mode'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_partition_mode')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_global_is_null = ({q_global} is None)",
            f"_no_nonnull_partition_modes = ({q_local} == 0)",
            f"assert _global_is_null == _no_nonnull_partition_modes, "
            f"f'violated: global_mode={{repr({q_global})}}, "
            f"nonnull_partition_mode_count={{repr({q_local})}}'",
        ]