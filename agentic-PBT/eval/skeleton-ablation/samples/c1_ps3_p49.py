class RegrSxySelfNullIffPartitionRegrSxysEmpty(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_sxy({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_sxy({val}, {val}).alias('_s'))"
            f".agg(F.array_compact(F.collect_list(F.col('_s'))).alias('_parts'))"
            f".collect()[0]._parts"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_local_empty = (len({q_local}) == 0)",
            f"_global_null = ({q_global} is None)",
            f"assert _global_null == _local_empty, "
            f"f'violated: global={{repr({q_global})}}, local={{repr({q_local})}}'",
        ]