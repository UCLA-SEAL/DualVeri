class AvgUniformPartitionAvgsEqualsGlobal(AggProperty):
    min_version = "3.4"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.avg({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.avg({val}).alias('_partition_avg'))"
            f".agg(F.array_distinct(F.array_compact(F.collect_list(F.col('_partition_avg')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_p65_parts = {q_local}",
            "_p65_uniform = (len(_p65_parts) == 1)",
            "_p65_common = (_p65_parts[0] if _p65_uniform else None)",
            f"_p65_both_nan = (_p65_uniform and {q_global} is not None and _p65_common is not None and ({q_global} != {q_global}) and (_p65_common != _p65_common))",
            f"_p65_finite_pair = (_p65_uniform and {q_global} is not None and _p65_common is not None and abs({q_global}) != float('inf') and abs(_p65_common) != float('inf'))",
            f"_p65_close = (_p65_uniform and {q_global} is not None and _p65_common is not None and ({q_global} == _p65_common or _p65_both_nan or (_p65_finite_pair and abs({q_global} - _p65_common) <= max(1e-6, 1e-6 * max(abs({q_global}), abs(_p65_common))))))",
            f"assert (not _p65_uniform) or _p65_close, f'violated: global={{{q_global}!r}}, common={{_p65_common!r}}, distinct_non_null_partition_avgs={{_p65_parts!r}}'",
        ]