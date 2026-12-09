class P27(AggProperty):
    min_version = "4.1.1"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.stddev_samp({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.stddev_samp({val}).alias('_s'))"
            f".agg(F.array_compact(F.collect_list(F.col('_s'))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"assert (not {q_local}) or ({q_global} is not None), "
            f"f'violated: per-key stddev_samp has defined values {{repr({q_local})}} "
            f"but global stddev_samp is {{repr({q_global})}}'"
        ]