class FirstIgnoreNullsInPartitionFirsts(AggProperty):
    min_version = "2.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.first({val}, ignorenulls=True).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"set(r[0] for r in {sink}.groupBy([{key}])"
            f".agg(F.first({val}, ignorenulls=True).alias('_p'))"
            f".where(F.col('_p').isNotNull())"
            f".select('_p')"
            f".collect())"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_parts = {q_local}",
            f"assert (({q_global} is None and len(_parts) == 0) or ({q_global} in _parts)), "
            f"f'violated: global={{repr({q_global})}}, per_key_non_null_firsts={{repr(_parts)}}'",
        ]