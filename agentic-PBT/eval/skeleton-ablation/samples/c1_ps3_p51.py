class LastRespectNullsInPartitionLasts(AggProperty):
    min_version = "3.4"
    key_types = ['int', 'bool', 'string']
    val_types = ['int', 'float', 'double']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.last({val}, ignorenulls=False).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"{sink}.groupBy([{key}])"
            f".agg(F.last({val}, ignorenulls=False).alias('_p'))"
            f".agg(F.array_compact(F.collect_list(F.col('_p'))).alias('_r'))"
            f".collect()[0]._r"
        )

    def emit_check(self, q_global, q_local):
        return [
            "_p51_math = __import__('math')",
            f"_p51_parts = [] if {q_local} is None else list({q_local})",
            (
                f"assert {q_global} is None or any("
                f"_x is not None and ("
                f"({q_global} == _x) or "
                f"(_p51_math.isnan(float({q_global})) and _p51_math.isnan(float(_x))) or "
                f"(abs(float({q_global}) - float(_x)) <= "
                f"1e-6 + 1e-6 * max(abs(float({q_global})), abs(float(_x))))"
                f") for _x in _p51_parts), "
                f"f'violated: global last {{repr({q_global})}} not in non-null per-key lasts {{repr(_p51_parts)}}'"
            ),
        ]