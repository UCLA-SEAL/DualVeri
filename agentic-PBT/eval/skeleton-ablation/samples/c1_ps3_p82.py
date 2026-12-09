class MedianUniformPartitionMediansEqualsGlobal(AggProperty):
    min_version = "3.4"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.median({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"tuple({sink}.groupBy([{key}])"
            f".agg(F.median({val}).alias('_m'))"
            f".where(F.col('_m').isNotNull())"
            f".agg(F.array_min(F.collect_list(F.col('_m'))).alias('_lo'), "
            f"F.array_max(F.collect_list(F.col('_m'))).alias('_hi'))"
            f".select(((F.col('_lo').isNotNull()) & (F.col('_lo') == F.col('_hi'))).alias('_guard'), "
            f"F.col('_lo').alias('_m'))"
            f".collect()[0])"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_p82_guard, _p82_common = {q_local}",
            f"_p82_global = {q_global}",
            "_p82_ok = ((not _p82_guard) or (_p82_global is not None and _p82_common is not None and (((_p82_global != _p82_global) and (_p82_common != _p82_common)) or (abs(float(_p82_global) - float(_p82_common)) <= (1e-6 + 1e-6 * max(abs(float(_p82_global)), abs(float(_p82_common))))))))",
            "assert _p82_ok, f'violated: global median {repr(_p82_global)} != uniform per-key median {repr(_p82_common)}'",
        ]