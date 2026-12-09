class StddevPopGeqPartitionMin(AggProperty):
    min_version = "2.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.stddev_pop({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.stddev_pop({val}).alias('_s'))"
            f".agg(F.min(F.col('_s')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_g = {q_global}",
            f"_l = {q_local}",
            "if _g is None and _l is None:",
            "    pass",
            "else:",
            "    assert _g is not None and _l is not None, "
            "f'violated: global={repr(_g)} local={repr(_l)}'",
            "    _tol = max(1e-6, 1e-6 * max(abs(_g), abs(_l)))",
            "    assert _g + _tol >= _l, "
            "f'violated: global stddev_pop {repr(_g)} < min per-key stddev_pop {repr(_l)}'",
        ]