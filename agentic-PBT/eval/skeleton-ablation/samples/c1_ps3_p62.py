class AnyValueIgnoreNullsMemberOfPartitionAnyValues(AggProperty):
    min_version = "3.5"
    key_types = ['int', 'bool', 'string']
    val_types = ['float', 'double']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.any_value({val}, True).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.any_value({val}, True).alias('_av'))"
            f".agg(F.array_distinct(F.array_compact(F.collect_list(F.col('_av')))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_p62_parts = [] if {q_local} is None else list({q_local})",
            f"_p62_ok = ({q_global} is None) or any((({q_global} == _p) or (({q_global} != {q_global}) and (_p != _p)) or (_p is not None and abs({q_global}) != float('inf') and abs(_p) != float('inf') and abs({q_global} - _p) <= max(1e-6, 1e-6 * max(abs({q_global}), abs(_p))))) for _p in _p62_parts)",
            f"assert _p62_ok, f'violated: global={{repr({q_global})}} not in per-key any_values={{repr(_p62_parts)}}'",
        ]