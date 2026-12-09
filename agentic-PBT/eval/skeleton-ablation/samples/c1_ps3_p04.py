class VarPopGeqPartitionMin(AggProperty):
    min_version = "1.6"

    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = []

    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.var_pop({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.var_pop({val}).alias('_v'))"
            f".agg(F.min(F.col('_v')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_g = {q_global}",
            f"_l = {q_local}",
            "assert (_g is None and _l is None) or (_g is not None and _l is not None), "
            "f'violated nullness: global={_g!r}, local_min={_l!r}'",
            "assert _g is None or _l is None or _g != _g or _l != _l or "
            "_g + (1e-6 + 1e-6 * max(abs(_g), abs(_l))) >= _l, "
            "f'violated: global={_g!r} < local_min={_l!r}'",
        ]