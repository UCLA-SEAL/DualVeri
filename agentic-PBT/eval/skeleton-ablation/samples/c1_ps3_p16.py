class CovarPopSelfGeqPartitionMin(AggProperty):
    min_version = "1.6"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.covar_pop({val}, {val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.covar_pop({val}, {val}).alias('_v'))"
            f".where(F.col('_v').isNotNull())"
            f".agg(F.min(F.col('_v')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_g = None if {q_global} is None else float({q_global})",
            f"_l = None if {q_local} is None else float({q_local})",
            "_both_null = (_g is None and _l is None)",
            "_both_nonnull = (_g is not None and _l is not None)",
            f"assert _both_null or _both_nonnull, f'violated: global={{{q_global}!r}}, local={{{q_local}!r}}'",
            "_tol = 1e-6 if not _both_nonnull else max(1e-6, 1e-6 * max(abs(_g), abs(_l)))",
            f"assert _both_null or (_both_nonnull and _g + _tol >= _l), f'violated: global={{{q_global}!r}} < local={{{q_local}!r}} (tol={{_tol!r}})'",
        ]