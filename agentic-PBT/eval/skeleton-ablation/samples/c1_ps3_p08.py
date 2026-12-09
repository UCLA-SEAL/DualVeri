class RegrSxxGeqPartitionMax(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_sxx({val}, {val2}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.regr_sxx({val}, {val2}).alias('_sxx'))"
            f".agg(F.max(F.col('_sxx')).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_g = {q_global}",
            f"_l = {q_local}",
            "if _g is None or _l is None:",
            "    assert _g is None and _l is None, f'violated: global={_g!r}, local_max={_l!r}'",
            "else:",
            "    _gf = float(_g)",
            "    _lf = float(_l)",
            "    if (_gf != _gf) or (_lf != _lf):",
            "        assert (_gf != _gf) and (_lf != _lf), f'violated: global={_g!r}, local_max={_l!r}'",
            "    else:",
            "        _tol = max(1e-6, 1e-6 * max(abs(_gf), abs(_lf)))",
            "        assert _gf + _tol >= _lf, f'violated: global={_g!r} < local_max={_l!r} (tol={_tol!r})'",
        ]