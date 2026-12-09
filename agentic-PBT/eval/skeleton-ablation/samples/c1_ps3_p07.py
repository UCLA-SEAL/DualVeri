class MedianBoundedByPartitionMedians(AggProperty):
    min_version = "3.4"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.median({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"tuple({sink}.groupBy([{key}])"
            f".agg(F.median({val}).alias('_m'))"
            f".where(F.col('_m').isNotNull())"
            f".agg(F.min(F.col('_m')).alias('_l'), F.max(F.col('_m')).alias('_r'))"
            f".collect()[0])"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_lo, _hi = {q_local}",
            f"assert ({q_global} is not None) or (_lo is None and _hi is None), "
            f"f'violated: global median is None but local median bounds are {{repr((_lo, _hi))}}'",
            f"assert ({q_global} is None) or (_lo is not None and _hi is not None), "
            f"f'violated: global median {{repr({q_global})}} but local median bounds are {{repr((_lo, _hi))}}'",
            f"_tol_lo = (1e-6 + 1e-6 * max(abs(_lo), abs({q_global}))) if ({q_global} is not None and _lo is not None) else 0.0",
            f"_tol_hi = (1e-6 + 1e-6 * max(abs(_hi), abs({q_global}))) if ({q_global} is not None and _hi is not None) else 0.0",
            f"assert ({q_global} is None) or ({q_global} >= _lo - _tol_lo), "
            f"f'violated: global median {{repr({q_global})}} below lower local median bound {{repr(_lo)}} with upper {{repr(_hi)}}'",
            f"assert ({q_global} is None) or ({q_global} <= _hi + _tol_hi), "
            f"f'violated: global median {{repr({q_global})}} above upper local median bound {{repr(_hi)}} with lower {{repr(_lo)}}'",
        ]