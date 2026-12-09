class AnyValueIgnoreNullsNullIffPartitionAnyValuesEmpty(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.any_value({val}, True).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.any_value({val}, True).alias('_av'))"
            f".agg(F.array_compact(F.collect_list(F.col('_av'))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_global_is_null = ({q_global} is None)",
            f"_local_values = [] if {q_local} is None else list({q_local})",
            "_local_empty = (len(_local_values) == 0)",
            f"assert _global_is_null == _local_empty, "
            f"f'violated: global_null={{_global_is_null}}, "
            f"local_empty={{_local_empty}}, "
            f"global={{repr({q_global})}}, "
            f"local={{repr(_local_values)}}'",
        ]