class LastIgnoreNullsInPartitionLasts(AggProperty):
    min_version = "1.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    val2_types = []
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        return f"{sink}.agg(F.last({val}, ignorenulls=True).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        return (
            f"set(row._r for row in "
            f"{sink}.groupBy({key})"
            f".agg(F.last({val}, ignorenulls=True).alias('_r'))"
            f".select(F.col('_r'))"
            f".collect() if row._r is not None)"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_parts = {q_local}",
            f"if _parts:",
            f"    assert {q_global} in _parts, "
            f"f'violated: global={{repr({q_global})}} not in non-null per-key lasts={{repr(_parts)}}'",
            f"else:",
            f"    assert {q_global} is None, "
            f"f'violated: no non-null per-key lasts but global={{repr({q_global})}}'",
        ]