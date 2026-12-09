class ProductNullIffPartitionProductsAllNull(AggProperty):
    min_version = "3.2"
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.product({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.product({val}).alias('_p'))"
            f".agg(F.array_size(F.array_compact(F.collect_list(F.col('_p')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} is None) == ({q_local} == 0), "
            f"f'violated: global product={{repr({q_global})}}, non-null partition products={{repr({q_local})}}'"
        ]