class ProductOneIfPartitionProductsAllOne(AggProperty):
    min_version = "3.2"

    key_types  = ['int', 'bool', 'string']
    val_types  = ['int', 'float', 'double']
    val2_types = []
    relation   = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.product({val}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"tuple({sink}.groupBy([{key}])"
            f".agg(F.product({val}).alias('_p'))"
            f".agg(F.array_compact(F.collect_list(F.col('_p'))).alias('_ps'))"
            f".select(F.size(F.col('_ps')).alias('_n'), "
            f"F.array_min(F.col('_ps')).alias('_min'), "
            f"F.array_max(F.col('_ps')).alias('_max'))"
            f".collect()[0])"
        )

    def emit_check(self, q_global, q_local):
        return [
            "import math",
            f"_p64_parts = {q_local}",
            "_p64_n, _p64_min, _p64_max = _p64_parts",
            f"_p64_g = {q_global}",
            "_p64_guard = (_p64_n > 0 and _p64_min == 1.0 and _p64_max == 1.0)",
            "assert (not _p64_guard) or (_p64_g is not None and math.isclose(float(_p64_g), 1.0, rel_tol=1e-6, abs_tol=1e-6)), "
            "f'violated: per-key non-null products are all 1; summary={repr(_p64_parts)}, global={repr(_p64_g)}'",
        ]