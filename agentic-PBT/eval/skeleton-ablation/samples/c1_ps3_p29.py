class P29(AggProperty):
    min_version = "1.6"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.kurtosis({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.kurtosis({val}).alias('_k'))"
            f".agg(F.count(F.col('_k')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert not ({q_local} and {q_local} > 0) or {q_global} is not None, "
            f"f'violated: per-key kurtosis defined count={{repr({q_local})}} "
            f"but global kurtosis is {{repr({q_global})}}'"
        ]