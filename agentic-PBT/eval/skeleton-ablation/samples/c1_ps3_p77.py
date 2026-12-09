class FirstRespectNullsNonNullMemberOfPartitionFirsts(AggProperty):
    min_version = "3.4"
    key_types  = ['int', 'bool', 'string']
    val_types  = ['float', 'double']
    val2_types = []
    relation   = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.first({val}, ignorenulls=False).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.first({val}, ignorenulls=False).alias('_pf'))"
            f".agg(F.array_compact(F.collect_list(F.col('_pf'))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_g = {q_global}",
            f"_parts = {q_local} or []",
            "_ok = (_g is None) or any((_x is not None) and ((_g == _x) or ((_g != _g) and (_x != _x)) or (abs(float(_g) - float(_x)) <= (1e-6 + 1e-6 * max(abs(float(_g)), abs(float(_x)))))) for _x in _parts)",
            "assert _ok, f'violated: {repr(_g)} not in non-null per-key firsts {repr(_parts)}'",
        ]