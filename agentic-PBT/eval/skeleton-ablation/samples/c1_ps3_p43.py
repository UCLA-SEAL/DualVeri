class RegrAvgxSelfNullIffPartitionRegrAvgxsEmpty(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_avgx({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_avgx({val}, {val}).alias('_rx'))"
            f".agg(F.array_compact(F.collect_list(F.col('_rx'))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_local_nonnull = {q_local} if {q_local} is not None else []",
            f"assert ({q_global} is None) == (len(_local_nonnull) == 0), "
            f"f'violated: global={{repr({q_global})}}, local_nonnull={{repr(_local_nonnull)}}'",
        ]