class P31_TrySumNonNegativeProjectionDefinedGeqPartitionMax(AggProperty):
    min_version = "4.1.1"
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return (
            f"{sink}.agg("
            f"F.try_sum(F.when(({val}) >= 0, {val})).alias('_r')"
            f").collect()[0]._r"
        )

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.try_sum(F.when(({val}) >= 0, {val})).alias('_s'))"
            f".agg(F.max(F.col('_s')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert {q_global} is None or {q_local} is None or {q_global} >= {q_local}, "
            f"f'violated: global try_sum {{repr({q_global})}} < max per-key try_sum {{repr({q_local})}}'",
        ]