class P55(AggProperty):
    min_version = "4.1.0"
    key_types = ['int', 'bool', 'string']
    val_types = ['int']
    relation = "custom"

    def emit_global(self, sink, key, val, val2=None):
        nn = f"F.when({val}.cast('long') < F.lit(0), -{val}.cast('long')).otherwise({val}.cast('long'))"
        return f"{sink}.agg(F.try_sum({nn}).alias('_r')).collect()[0]._r"

    def emit_local_recombine(self, sink, key, val, val2=None):
        nn = f"F.when({val}.cast('long') < F.lit(0), -{val}.cast('long')).otherwise({val}.cast('long'))"
        return (
            f"[row._s for row in {sink}.groupBy([{key}])"
            f".agg(F.try_sum({nn}).alias('_s'))"
            f".collect()]"
        )

    def emit_check(self, q_global, q_local):
        return [
            f"_parts = {q_local}",
            f"assert {q_global} is None or all(_p is not None for _p in _parts), "
            f"f'violated: global try_sum defined={{repr({q_global})}} but per-key try_sums={{repr(_parts)}}'",
        ]