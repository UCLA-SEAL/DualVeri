class P61(AggProperty):
    min_version = "4.1.1"
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.skewness({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.skewness({val}).alias('_sk'))"
            f".agg(F.size(F.array_compact(F.collect_list(F.col('_sk')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert ({q_global} is None) == ({q_local} == 0), "
            f"f'violated: global skewness null={{repr({q_global} is None)}} "
            f"but compacted per-key skewness count={{repr({q_local})}}; "
            f"global={{repr({q_global})}}'"
        ]