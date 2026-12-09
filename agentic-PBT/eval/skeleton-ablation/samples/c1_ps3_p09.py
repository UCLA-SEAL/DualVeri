class RegrAvgxBoundedByPartitionRegrAvgx(AggProperty):
    min_version = "4.1.1"
    val_types = ['int', 'float', 'double']
    val2_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.regr_avgx({val}, {val2}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"tuple({sink}.groupBy({key})"
            f".agg(F.regr_avgx({val}, {val2}).alias('_m'))"
            f".agg(F.min(F.col('_m')).alias('_l'), F.max(F.col('_m')).alias('_h'))"
            f".collect()[0])"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_lo, _hi = {q_local}",
            f"if _lo is not None and _hi is not None:",
            f"    assert {q_global} is not None, f'violated: global is null but bounds are {{repr((_lo, _hi))}}'",
            f"    assert {q_global} >= _lo - max(1e-6, 1e-6 * abs(_lo)), f'violated: {{repr({q_global})}} < lower {{repr(_lo)}}'",
            f"    assert {q_global} <= _hi + max(1e-6, 1e-6 * abs(_hi)), f'violated: {{repr({q_global})}} > upper {{repr(_hi)}}'",
        ]